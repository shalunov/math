import SharpMarkedImageDefinable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

theorem sharp_actual_inner_finite_maps (V : ZFCModel.{0}) (I : V.obj → Prop)
    (h : SharpActualInnerZF V I) (φ : Formula) (p q U : V.obj)
    (code : ∀ x, φ.holds V.mem (push x (push p (V.env q))) ↔ I x) :
    ∀ n, V.mem n V.omega → ∀ f, V.Map f n U →
      (∀ i y, V.atPair f i y → I y) → I f := by
  let J (x p q : V.obj) := φ.holds V.mem (push x (push p (V.env q)))
  have dp (i a b : Nat) : V.D (fun s => J (s i) (s a) (s b)) := by
    refine ⟨sharpRename (push i (push a (fun _ => b))) φ,fun s => ?_⟩
    have eq : s ∘ push i (push a (fun _ => b)) = push (s i) (push (s a) (V.env (s b))) := by
      funext n; rcases n with _|_|n <;> rfl
    exact (sharp_rename _ _ _ _).trans (eq ▸ Iff.rfl)
  have dd : V.D (fun s => ∃ f, V.Map f (s 0) (s 1) ∧
      (∀ i y, V.atPair f i y → J y (s 2) (s 3)) ∧ ¬ J f (s 2) (s 3)) := by
    apply D.some
    apply D.both (D.graph V 0 1 2)
    exact (D.every (D.every ((D.atPair V 2 1 0).imp (dp 0 5 6)))).both (dp 0 3 4).neg
  obtain ⟨Bad,rBad⟩ := V.cut V.omega (push U (push p (V.env q)))
    (fun s => ∃ f, V.Map f (s 0) (s 1) ∧
      (∀ i y, V.atPair f i y → J y (s 2) (s 3)) ∧ ¬ J f (s 2) (s 3)) dd
  change ∀ n, V.mem n Bad ↔ V.mem n V.omega ∧
    ∃ f, V.Map f n U ∧ (∀ i y, V.atPair f i y → J y p q) ∧ ¬ J f p q at rBad
  have rb (n : V.obj) : V.mem n Bad ↔ V.mem n V.omega ∧
      ∃ f, V.Map f n U ∧ (∀ i y, V.atPair f i y → I y) ∧ ¬ I f := by simpa only [J,code] using rBad n
  intro n nr f fm fc
  by_contra fail
  obtain ⟨k,kB,min⟩ := V.laws.foundation Bad (nonempty_set ((rb _).mpr ⟨nr,f,fm,fc,fail⟩))
  obtain ⟨kr,F,mF,fC,fBad⟩ := (rb k).mp kB
  have each (j : V.obj) (jk : V.mem j k) (G : V.obj) (gJ : V.Map G j U)
      (gc : ∀ i y, V.atPair G i y → I y) :
      I G := Classical.byContradiction fun no =>
    min _ jk ((rb _).mpr ⟨V.omega_ord.1 _ kr _ jk,G,gJ,gc,no⟩)
  apply fBad
  rcases V.pred k kr with rfl|⟨j,jω,rfl⟩
  · have eq : F = V.empty := V.laws.ext _ _ fun z =>
      ⟨fun zF => (mF.1 _ zF).elim (fun i h => ((V.laws.empty_spec i h.1).elim)),
        fun h => (V.laws.empty_spec _ h).elim⟩
    exact eq.symm ▸ h.zero
  · have jS := (V.mem_succ j j).mpr (.inr rfl)
    have lift (i : V.obj) (hi : V.mem i j) : V.mem i (V.succ j) :=
      (V.mem_succ _ _).mpr (.inl hi)
    obtain ⟨G,gR⟩ := V.relate j U (V.env F) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    change V.Rel j U G (fun i y => V.atPair F i y) at gR
    obtain ⟨gm,read⟩ := gR.map (fun i ij =>
      ⟨_,(mF.2 _ (lift _ ij)).1,(mF.2 _ (lift _ ij)).2,fun y _ h => (map_at mF h).symm⟩)
    have sub (i y : V.obj) (h : V.atPair G i y) : V.atPair F i y :=
      (gR.2 _ _ (pair_domain gm h).1 (pair_domain gm h).2).mp h
    have gc := each j jS G gm (fun i y h => fC _ _ (sub _ _ h))
    have jc := h.ordinals _ (ord_mem V.omega_ord jω)
    let last := V.ordered j (V.app F j)
    have lc : I last := h.pair _ _ (h.pair _ _ jc jc) (h.pair _ _ jc (fC _ _ (mF.2 _ jS).2))
    have eq : F = V.sUnion (V.pair G (V.singleton last)) := V.laws.ext _ _ fun z => by
      rw [V.laws.union_spec]
      constructor
      · intro h
        obtain ⟨i,iS,rfl⟩ := mF.1 _ h
        rcases (V.mem_succ _ _).mp iS with ij|rfl
        · have v := map_at mF (read i ij)
          exact ⟨G,(V.laws.pair_spec _ _ _).mpr (.inl rfl),v.symm ▸ (gm.2 _ ij).2⟩
        · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      · rintro ⟨A,a,h⟩
        rcases (V.laws.pair_spec _ _ _).mp a with rfl|rfl
        · obtain ⟨i,_,rfl⟩ := gm.1 _ h
          exact sub _ _ h
        · have e := ((V.laws.pair_spec _ _ _).mp h).elim id id
          exact e.symm ▸ (mF.2 _ jS).2
    exact eq.symm ▸ h.union _ (h.pair _ _ gc (h.pair _ _ lc lc))

theorem sharp_marked_name_image_finite_maps (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (U : (extension M g).obj)
    {n f : (extension M g).obj} (nf : (extension M g).mem n (extension M g).omega)
    (fm : (extension M g).Map f n U)
    (vals : ∀ i y, (extension M g).atPair f i y → sharpMarkedGenericImage M g B y) :
    sharpMarkedGenericImage M g B f := by
  obtain ⟨p,q,φ,code⟩ := sharp_marked_name_image_definable M g B
  exact sharp_actual_inner_finite_maps (extension M g) _ (sharp_marked_name_image_ZF M g pc lc)
    φ p q U code n nf f fm vals

end IU13B2.Dyadic.InternalTree.Loom
