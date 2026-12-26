import SINOneEdge16410
import SINEntourages16410

/-! Actual conjugation transports every internally finite weighted word.
The original factor list and its full prefix-product scan are both
mapped as internal graphs, while the entire numeric allocation is held
fixed. Thus the exact weighted gauge is invariant under both common
translations, without assuming its unproved triangle inequality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}} (G : GroupCode M)

private theorem asso {x y z : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hz : M.mem z G.carrier) :
    G.prod (G.prod x y) z = G.prod x (G.prod y z) := G.assoc _ _ _ hx hy hz

private theorem lc {x : M.obj} (hx : M.mem x G.carrier) : G.prod G.id x = x := (G.unit_law x hx).1
private theorem rc {x : M.obj} (hx : M.mem x G.carrier) : G.prod x G.id = x := (G.unit_law x hx).2
private theorem il {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod (G.inverse x) x = G.id := (G.inv_law x hx).1
private theorem ir {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod x (G.inverse x) = G.id := (G.inv_law x hx).2

theorem conjugate_mem {g x : M.obj} (hg : M.mem g G.carrier) (hx : M.mem x G.carrier) :
    M.mem (conjugate G g x) G.carrier := product_mem G (product_mem G hg hx) (inverse_mem G hg)

theorem conjugate_unit {g : M.obj} (hg : M.mem g G.carrier) : conjugate G g G.id = G.id := by
  unfold conjugate
  rw [rc G hg,ir G hg]

theorem conjugate_prod {g x y : M.obj} (hg : M.mem g G.carrier) (hx : M.mem x G.carrier)
    (hy : M.mem y G.carrier) :
    G.prod (conjugate G g x) (conjugate G g y) = conjugate G g (G.prod x y) := by
  unfold conjugate
  have ig := inverse_mem G hg
  have gx := product_mem G hg hx
  have u := product_mem G gx ig
  have gy := product_mem G hg hy
  rw [← asso G u gy ig,← asso G u hg hy,asso G gx ig hg,il G hg,rc G gx,asso G hg hx hy]

theorem conjugate_cancel {g x : M.obj} (hg : M.mem g G.carrier) (hx : M.mem x G.carrier) :
    conjugate G (G.inverse g) (conjugate G g x) = x := by
  unfold conjugate
  have ig := inverse_mem G hg
  have gx := product_mem G hg hx
  rw [inverse_inverse G hg,← asso G ig gx ig,← asso G ig hg hx,il G hg,lc G hx,
    asso G hx ig hg,il G hg,rc G hx]

private def Op (M : ZFCModel.{0}) (mul x y z : M.obj) : Prop :=
  ∃ p, p = M.ordered x y ∧ M.atPair mul p z

private theorem dOp (M : ZFCModel.{0}) (mul x y z : Nat) :
    M.D (fun s => Op M (s mul) (s x) (s y) (s z)) := by unfold Op; sets16410

private theorem op_iff {x y z : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    Op M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,m⟩ := G.binary
  constructor
  · rintro ⟨_,rfl,p⟩
    exact map_at m p
  · rintro rfl
    exact ⟨_,rfl,(m.2 _ ((hP _).mpr ⟨_,_,hx,hy,rfl⟩)).2⟩

private def RawConjugate (M : ZFCModel.{0}) (mul inv g x z : M.obj) : Prop :=
  ∃ ig r, M.atPair inv g ig ∧ Op M mul g x r ∧ Op M mul r ig z

private theorem dRawConjugate (M : ZFCModel.{0}) (mul inv g x z : Nat) :
    M.D (fun s => RawConjugate M (s mul) (s inv) (s g) (s x) (s z)) := by
  unfold RawConjugate
  exact D.some (D.some ((D.atPair M (inv+2) (g+2) 1).both
    ((dOp M (mul+2) (g+2) (x+2) 0).both (dOp M (mul+2) 0 1 (z+2)))))

private theorem raw_conjugate_iff {g x z : M.obj} (hg : M.mem g G.carrier) (hx : M.mem x G.carrier) :
    RawConjugate M G.mul G.inv g x z ↔ conjugate G g x = z := by
  constructor
  · rintro ⟨ig,r,p,q,t⟩
    have iv := map_at G.unary p
    have gv := (op_iff G hg hx).mp q
    subst ig r
    exact (op_iff G (product_mem G hg hx) (inverse_mem G hg)).mp t
  · rintro rfl
    exact ⟨_,_,(G.unary.2 _ hg).2,(op_iff G hg hx).mpr rfl,
      (op_iff G (product_mem G hg hx) (inverse_mem G hg)).mpr rfl⟩

/-- The pointwise conjugate of any actual internally coded roster. -/
theorem conjugate_map {g l A : M.obj} (hg : M.mem g G.carrier) (hm : M.Map l A G.carrier) :
    ∃ k, M.Map k A G.carrier ∧ ∀ i, M.mem i A → M.app k i = conjugate G g (M.app l i) := by
  let pars := push l (push G.mul (push G.inv (M.env g)))
  obtain ⟨r,hr⟩ := M.relate A G.carrier pars
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ RawConjugate M (s 3) (s 4) (s 5) x (s 1))
    (D.some ((D.atPair M 6 1 0).both (dRawConjugate M 7 8 9 0 2)))
  obtain ⟨k,km,read⟩ := select hr (fun i hi => by
    have hx := (hm.2 i hi).1
    exact ⟨_,conjugate_mem G hg hx,_,(hm.2 i hi).2,(raw_conjugate_iff G hg hx).mpr rfl⟩)
  refine ⟨k,km,fun i hi => ?_⟩
  obtain ⟨x,p,q⟩ := read i hi
  have e := map_at hm p
  subst x
  exact ((raw_conjugate_iff G hg (hm.2 i hi).1).mp q).symm

theorem weighted_word_conjugate {t basis powers g x a b : M.obj}
    (B : NormalCubeBasis G t basis) (hg : M.mem g G.carrier)
    (W : WeightedWord M M.empty M.omega G.carrier G.mul G.id basis powers x a b) :
    WeightedWord M M.empty M.omega G.carrier G.mul G.id basis powers (conjugate G g x) a b := by
  obtain ⟨n,l,v,alloc,hn,lm,vm,raw,edges,al⟩ := W
  obtain ⟨p,hp,pn⟩ := (raw_word_value G hn lm).mp raw
  obtain ⟨k,km,kr⟩ := conjugate_map G hg lm
  obtain ⟨q,qm,qr⟩ := conjugate_map G hg hp.map
  have zeroTop : M.mem M.empty (M.succ n) := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|r|h
    · exact (M.mem_succ _ _).mpr (.inr e)
    · exact (M.mem_succ _ _).mpr (.inl r)
    · exact (M.laws.empty_spec _ h).elim
  have q₀ : M.app q M.empty = G.id :=
    (qr _ zeroTop).trans (hp.start ▸ conjugate_unit G hg)
  have step (i) (hi : M.mem i n) : M.app q (M.succ i) = G.prod (M.app q i) (M.app k i) := by
    have hiTop := (M.mem_succ n i).mpr (.inl hi)
    have hn1 := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
    have htop : M.mem (M.succ i) (M.succ n) := by
      rcases M.omega_ord.2.2 _ _ hn1 hn with e|lt|bad
      · exact (M.mem_succ _ _).mpr (.inr e)
      · exact (M.mem_succ _ _).mpr (.inl lt)
      · rcases (M.mem_succ i n).mp bad with l|e
        · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ l)).elim
        · exact (not_self M _ (e ▸ hi)).elim
    rw [qr _ htop,qr _ hiTop,kr _ hi,hp.step _ hi,conjugate_prod G hg (hp.map.2 _ hiTop).1 (lm.2 _ hi).1]
  have eq : M.app q n = conjugate G g x := (qr _ ((M.mem_succ _ _).mpr (.inr rfl))).trans
    (congrArg (conjugate G g) (map_at hp.map pn))
  have qval : WordValue G k n (conjugate G g x) :=
    ⟨q,⟨qm,q₀,step⟩,eq ▸ (qm.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2⟩
  refine ⟨n,k,v,alloc,hn,km,vm,(raw_word_value G hn km).mpr qval,?_ ,al⟩
  intro i y j U hi ie ij ju
  have ky := (map_at km ie).symm.trans (kr i hi)
  have jω := (pair_domain vm ij).2
  have u : M.app basis j = U := map_at B.map ju
  rw [ky,← u]
  exact B.normal j jω _ _ hg (u.symm ▸ edges _ _ _ _ hi (lm.2 i hi).2 ij ju)

theorem word_cut_conjugate {t basis powers g x : M.obj}
    (B : NormalCubeBasis G t basis) (hg : M.mem g G.carrier) (hx : M.mem x G.carrier)
    (r : Radius M) :
    WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x r.num r.den ↔
    WordCut M M.empty M.omega G.carrier G.mul G.id basis powers (conjugate G g x) r.num r.den := by
  have f (v h : M.obj) (hh : M.mem h G.carrier)
      (c : WordCut M M.empty M.omega G.carrier G.mul G.id basis powers v r.num r.den) :
      WordCut M M.empty M.omega G.carrier G.mul G.id basis powers (conjugate G h v) r.num r.den := by
    obtain ⟨a,b,ha,hb,nz,word,cmp⟩ := c
    exact ⟨a,b,ha,hb,nz,weighted_word_conjugate G B hh word,cmp⟩
  exact ⟨f x g hg,fun h => conjugate_cancel G hg hx ▸
    f (conjugate G g x) (G.inverse g) (inverse_mem G hg) h⟩

theorem word_cut_biinvariance {t basis powers g x y : M.obj}
    (B : NormalCubeBasis G t basis) (hg : M.mem g G.carrier)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (r : Radius M) :
    let C z := WordCut M M.empty M.omega G.carrier G.mul G.id basis powers z r.num r.den
    (C (difference G x y) ↔ C (difference G (G.prod g x) (G.prod g y))) ∧
    (C (difference G x y) ↔ C (difference G (G.prod x g) (G.prod y g))) := by
  change (_ ↔ _) ∧ (_ ↔ _)
  constructor
  · rw [difference_left G hg hx hy]
  · rw [difference_right G hg hx hy]
    exact word_cut_conjugate G B (inverse_mem G hg) (product_mem G (inverse_mem G hx) hy) r

end IU16410.SINMetric

#print axioms IU16410.SINMetric.conjugate_prod
#print axioms IU16410.SINMetric.conjugate_map
#print axioms IU16410.SINMetric.weighted_word_conjugate
#print axioms IU16410.SINMetric.word_cut_conjugate
#print axioms IU16410.SINMetric.word_cut_biinvariance
