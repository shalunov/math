import RelayAttemptCanonicalRowNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def NodeCanonicalRow (M : ZFCModel.{0}) (n E J l c i σ : M.obj) :=
  ∃ e f, M.atPair E i e ∧ StageArrow M J i l f ∧
    ∀ x y, M.atPair σ x y ↔ AttemptCanonicalRead M n e f c x y

theorem actual_attempt_canonical_node {O E J L F π Q A n p l c : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (nw : M.mem n M.omega) (nn : M.mem M.empty n) (lw : M.mem l M.omega)
    (pm : M.Map p n M.omega) (base : M.atPair p M.empty M.empty)
    (path : ∀ k j i a, M.mem k j → M.atPair p k i → M.atPair p j a → M.atPair O i a)
    (last : ∀ k i, M.atPair p k i → TreeStep M O i l)
    (em : ∀ i, M.mem i M.omega → ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (ac : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (cm : Elementary M (M.app L l) Q c)
    (root : ∀ f x, StageArrow M J M.empty l f → M.mem x (M.app L M.empty) →
      M.atPair π x (M.app c (M.app f x))) :
    ∃ g, ActualAttemptNode M M.omega M.empty O E J π Q (M.ordered n (M.ordered p g)) ∧
      ∀ i σ, M.atPair g i σ → NodeCanonicalRow M n E J l c i σ := by
  obtain ⟨D,dd⟩ := M.cartesian A Q
  let C := M.power D
  have live (i : M.obj) (hit : ∃ k, M.atPair p k i) :
      ∃ e f a σ, M.mem σ C ∧ M.atPair E i e ∧ StageArrow M J i l f ∧
        AttemptPrefixDomain M e n a ∧ AttemptAtomic M σ a Q ∧
        ∀ x y, M.atPair σ x y ↔ AttemptCanonicalRead M n e f c x y := by
    obtain ⟨k,ki⟩ := hit
    have iw := (pair_domain pm ki).2
    obtain ⟨e,ee,ev⟩ := em i iw
    obtain ⟨f,ff⟩ := orig.arrow _ _ iw lw (last _ _ ki)
    have fe := orig.admissible _ _ _ iw lw (last _ _ ki) ff
    obtain ⟨a,σ,ad,sg,reads⟩ := actual_attempt_canonical_row ev fe.1 cm.1 fe.2.1 cm.2.1
      (fun x y xx yy => (fe.mem_iff xx yy).symm)
      (fun x y xx yy => (cm.mem_iff xx yy).symm)
    have sr : M.sub σ D := by
      intro w ww
      obtain ⟨x,y,xa,yq,rfl⟩ := sg.1.1 _ ww
      obtain ⟨k,_,kx⟩ := (ad _).mp xa
      exact (dd _).mpr ⟨x,y,ac _ iw _ (pair_domain ev kx).2,yq,rfl⟩
    exact ⟨e,f,a,σ,(M.laws.power_spec _ _).mpr sr,ee,ff,ad,sg,reads⟩
  obtain ⟨g,gr⟩ := M.relate M.omega C (push p (push n (push E (push J (push l (M.env c))))))
    (fun q => (∃ k, M.atPair (q 2) k (q 0)) ∧ NodeCanonicalRow M (q 3) (q 4) (q 5) (q 6) (q 7) (q 0) (q 1))
    (by unfold NodeCanonicalRow StageArrow AttemptCanonicalRead; sets16410)
  change M.Rel M.omega C g (fun i σ => (∃ k, M.atPair p k i) ∧ NodeCanonicalRow M n E J l c i σ) at gr
  have read {i σ : M.obj} (r : M.atPair g i σ) :
      (∃ k, M.atPair p k i) ∧ NodeCanonicalRow M n E J l c i σ := by
    obtain ⟨j,u,jw,uc,eq⟩ := gr.1 _ r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact (gr.2 _ _ jw uc).mp r
  have uniq {i σ τ : M.obj} (r : M.atPair g i σ) (s : M.atPair g i τ) : σ = τ := by
    obtain ⟨_,e,f,ei,fi,rs⟩ := read r
    obtain ⟨_,e',f',ej,fj,rt⟩ := read s
    obtain rfl := ef _ _ _ ei ej
    obtain rfl := orig.unique _ _ _ _ fi fj
    exact M.laws.ext _ _ (fun z => by
      constructor
      · intro h
        obtain ⟨j,u,_,uc,eq⟩ := gr.1 _ r
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
        obtain ⟨x,y,_,_,rfl⟩ := (dd _).mp ((M.laws.power_spec _ _).mp uc _ h)
        exact (rt _ _).mpr ((rs _ _).mp h)
      · intro h
        obtain ⟨j,u,_,uc,eq⟩ := gr.1 _ s
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
        obtain ⟨x,y,_,_,rfl⟩ := (dd _).mp ((M.laws.power_spec _ _).mp uc _ h)
        exact (rs _ _).mpr ((rt _ _).mp h))
  have rows {i σ : M.obj} (r : M.atPair g i σ) :
      ∃ e a, M.atPair E i e ∧ AttemptPrefixDomain M e n a ∧ AttemptAtomic M σ a Q := by
    obtain ⟨hit,ei,fi,er,fr,rs⟩ := read r
    obtain ⟨e,f,a,t,tc,ee,ff,ad,tg,tr⟩ := live _ hit
    have iw := (pair_domain pm hit.choose_spec).2
    have rt := (gr.2 _ _ iw tc).mpr ⟨hit,e,f,ee,ff,tr⟩
    exact ⟨e,a,ee,ad,(uniq r rt).symm ▸ tg⟩
  refine ⟨g,⟨n,p,g,_,rfl,rfl,nw,nn,LevyGraph.of_map pm,base,path,?_,?_,?_,?_,?_,?_⟩,
    fun _ _ rr => (read rr).2⟩
  · intro i
    constructor
    · intro hit
      obtain ⟨e,f,a,σ,sc,ee,ff,ad,tg,tr⟩ := live i hit
      exact ⟨σ,(gr.2 _ _ (pair_domain pm hit.choose_spec).2 sc).mpr ⟨hit,e,f,ee,ff,tr⟩⟩
    · rintro ⟨σ,h⟩
      exact (read h).1
  · exact fun _ _ _ => uniq
  · intro u uu
    obtain ⟨i,σ,_,_,rfl⟩ := gr.1 _ uu
    exact ⟨i,σ,rfl⟩
  · exact fun _ _ => rows
  · intro σ r w ww
    obtain ⟨e,a,ee,ad,sa⟩ := rows r
    obtain ⟨x,y,xa,yq,rfl⟩ := sa.1.1 _ ww
    obtain ⟨_,e',f,ee',ff,rs⟩ := read r
    obtain rfl := ef _ _ _ ee ee'
    obtain ⟨_,u,fx,cy⟩ := (rs _ _).mp ww
    obtain ⟨_,ev,ep⟩ := em _ M.laws.infinity.1.1
    obtain rfl := ef _ _ _ ee ev
    obtain ⟨k,kn,kx⟩ := (ad _).mp xa
    have xl := (pair_domain ep kx).2
    have fe := orig.admissible _ _ _ M.laws.infinity.1.1 lw (last _ _ base) ff
    have yval := (congrArg (M.app c) (map_at fe.1 fx)).trans (map_at cm.1 cy)
    exact yval ▸ root _ _ ff xl
  · intro i j σ τ h x y u v k iσ jτ ij ek kh xy xu yv
    obtain ⟨⟨a,ai⟩,e,f,ee,ff,rs⟩ := read iσ
    obtain ⟨⟨b,bj⟩,e',f',ee',ff',rt⟩ := read jτ
    have iw := (pair_domain pm ai).2
    have jw := (pair_domain pm bj).2
    have eh := orig.admissible _ _ _ iw jw (.inr ij) ⟨k,ek,kh⟩
    have ein := orig.admissible _ _ _ iw lw (last _ _ ai) ff
    have ejn := orig.admissible _ _ _ jw lw (last _ _ bj) ff'
    obtain ⟨_,s,fs,su⟩ := (rs _ _).mp xu
    obtain ⟨_,t,ft,tv⟩ := (rt _ _).mp yv
    have xl := (pair_domain ein.1 fs).1
    have co := orig.cocycle _ _ _ _ _ _ iw jw lw (.inr ij) (last _ _ bj) ⟨k,ek,kh⟩ ff' ff _ xl
    have ev : M.app c (M.app f x) = u := (congrArg (M.app c) (map_at ein.1 fs)).trans (map_at cm.1 su)
    have fv : M.app c (M.app f' y) = v := (congrArg (M.app c) (map_at ejn.1 ft)).trans (map_at cm.1 tv)
    rw [← ev,← fv,co,map_at eh.1 xy]

end IU13B2.Dyadic.InternalTree.Loom
