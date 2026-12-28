import RelayAttemptBranchNestedNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def AttemptLength (M : ZFCModel.{0}) (X a : M.obj) :=
  ∃ p g, X = M.ordered a (M.ordered p g)

theorem attempt_length_D (M : ZFCModel.{0}) (x a : Nat) :
    M.D (fun q => AttemptLength M (q x) (q a)) := by
  have w : ∀ X A, AttemptLength M X A ↔ ∃ p g h, X = M.ordered A h ∧ h = M.ordered p g := by
    intro X A
    exact ⟨fun ⟨p,g,r⟩ => ⟨p,g,_,r,rfl⟩,fun ⟨p,g,h,r,s⟩ => ⟨p,g,r.trans (congrArg (M.ordered A) s)⟩⟩
  refine D.congr ?_ (fun _ => (w _ _).symm)
  sets16410

private theorem singleton_no_loop (M : ZFCModel.{0}) (x : M.obj) : ¬ M.mem x x := by
  intro xx
  have sx : M.mem x (M.singleton x) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨y,ys,h⟩ := M.laws.foundation _ (nonempty_set sx)
  have eq : y = x := ((M.laws.pair_spec _ _ _).mp ys).elim id id
  exact h _ (eq.symm ▸ xx) sx

theorem actual_attempt_branch_length {O E J π Q R μ s : M.obj}
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map s M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app s (M.succ n)) (M.app s n)) :
    ∀ i, M.mem i M.omega → ∀ a, AttemptLength M (M.app s i) a → M.mem i a := by
  have rel : ∀ i, M.mem i M.omega → ∀ X a, M.atPair s i X → AttemptLength M X a → M.mem i a := by
    refine M.induct (M.env s) (fun q =>
      ∀ X a, M.atPair (q 1) (q 0) X → AttemptLength M X a → M.mem (q 0) a)
      (by apply D.every; apply D.every; apply D.imp; apply D.atPair; apply D.imp;
          apply attempt_length_D; apply D.atom) ?_ ?_
    · intro X a x l
      obtain ⟨n,p,g,h,enc,rfl,_,en,_,_,_,_,_,_,_,_,_⟩ := r _ (pair_domain sm x).2
      obtain ⟨p',g',enc'⟩ := l
      exact (attempt_encoding_unique enc enc').1 ▸ en
    · intro k kw ih X a x la
      have kr := (sm.2 _ kw).1
      have step : M.atPair μ X (M.app s k) := (map_at sm x) ▸ b k kw
      obtain ⟨n,p,g,n',p',g',h,h',ex,eh,ey,eh',nn',_,_⟩ := (m _ _ (pair_domain sm x).2 kr).mp step
      subst h
      subst h'
      obtain ⟨p₁,g₁,e₁⟩ := la
      obtain ⟨rfl,_,_⟩ := attempt_encoding_unique ex e₁
      have kn := ih _ _ (sm.2 _ kw).2 ⟨_,_,ey⟩
      obtain ⟨u,pu,gu,hu,ee,rfl,nw,_,_,_,_,_,_,_,_,_,_⟩ := r _ (pair_domain sm x).2
      obtain ⟨rfl,_,_⟩ := attempt_encoding_unique ex ee
      have no := ord_mem M.omega_ord nw
      have op := ord_mem no nn'
      have sk := ordinal_succ_native (ord_mem M.omega_ord kw)
      rcases ord_compare sk op with rev|lt
      · rcases ord_compare op sk with fw|gt
        · have e := M.laws.ext _ _ (fun z => ⟨fw z,rev z⟩)
          exact e.symm ▸ nn'
        · have self := (M.mem_succ _ _).mp gt
          rcases self with lt|eq
          · exact False.elim (singleton_no_loop M _ ((ord_mem M.omega_ord kw).1 _ lt _ kn))
          · exact False.elim (singleton_no_loop M _ (eq ▸ kn))
      · exact no.1 _ nn' _ lt
  intro i iw a sa
  exact rel _ iw _ _ (sm.2 _ iw).2 sa

end IU13B2.Dyadic.InternalTree.Loom
