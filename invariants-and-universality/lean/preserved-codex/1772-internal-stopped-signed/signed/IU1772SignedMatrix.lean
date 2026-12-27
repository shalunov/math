import IU1772SignedBoolean
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! The reflexive symmetrization on the actual prefix, and the edge
table of the union of the first graphs. -/

def RawBit (K x y p : ZFSet.{u}) :=
  x = y ∨ (x ∈ y ∧ pair (pair x y) p ∈ K) ∨ (y ∈ x ∧ pair (pair y x) p ∈ K)

def guest (M t C K : ZFSet.{u}) :=
  pairSep (fun a p => split M a fun x y => RawBit K x y p) (prod t t) C

def HostBit (M a p : ZFSet.{u}) :=
  split M p fun _ g => split M g fun _ F => a ∈ F

def host (M t C : ZFSet.{u}) := pairSep (HostBit M) (prod t t) C

section
variable {A : Type (u+1)} {ctx : Env M A} {d l m s : A → ZFSet.{u}} (W : Space M)
include W

def doubleEdge (hx : Slot ctx d) (hy : Slot ctx l) (hp : Slot ctx m) (hk : Slot ctx s) :
    Test ctx (fun v => pair (pair (d v) (l v)) (m v) ∈ s v) := by
  apply ((Test.pairIs W hx.up hy.up Slot.new).and (Test.edge W Slot.new hp.up hk.up)).ex.iff_of
  intro v h
  exact ⟨fun ⟨w,_,e,k⟩ => by dsimp only at e k; subst w; exact k,
    fun k => ⟨_,W.pairing (hx.inside h) (hy.inside h),rfl,k⟩⟩

theorem guest_mem (ht : t ∈ M) (hc : C ∈ M) (hk : K ∈ M) : guest M t C K ∈ M := by
  have v := two hk ht
  have m := (parameter v 0).up.up.up.up
  exact relation W (W.prod ht ht) hc v _
    (splitTest W Slot.new.up (fun z x y => RawBit K x y z.1)
      ((Test.eq Slot.new.up Slot.new).or
        (((Test.mem Slot.new.up Slot.new).and (doubleEdge W Slot.new.up Slot.new Slot.new.up.up m)).or
          ((Test.mem Slot.new Slot.new.up).and (doubleEdge W Slot.new Slot.new.up Slot.new.up.up m)))))

theorem host_mem (ht : t ∈ M) (hc : C ∈ M) : host M t C ∈ M := by
  have v := two ht hc
  exact relation W (W.prod ht ht) hc v _ (splitTest W (ctx := (root M (push t (fun _ => C))).more.more) Slot.new
    (fun z _ g => split M g fun _ F => z.2.1 ∈ F)
    (splitTest W (ctx := (root M (push t (fun _ => C))).more.more.more.more) Slot.new (fun z _ F => z.2.2.2.1 ∈ F) (Test.mem Slot.new.up.up.up.up.up Slot.new)))

theorem guest_bit (ht : t ∈ M) (hx : x ∈ t) (hy : y ∈ t) (hp : p ∈ C) :
    pair (pair x y) p ∈ guest M t C K ↔ RawBit K x y p :=
  rel_pair.trans ((and_iff_right (pair_mem_prod.mpr ⟨hx,hy⟩)).trans ((and_iff_right hp).trans
    (split_iff.trans ((and_iff_right (W.down ht hx)).trans (and_iff_right (W.down ht hy))))))

theorem host_bit (ha : a ∈ prod t t) (hp : pair p (pair v f) ∈ C)
    (hm : p ∈ M) (hv : v ∈ M) (hf : f ∈ M) :
    pair a (pair p (pair v f)) ∈ host M t C ↔ a ∈ f :=
  rel_pair.trans ((and_iff_right ha).trans ((and_iff_right hp).trans
    (split_iff.trans ((and_iff_right hm).trans ((and_iff_right (W.pairing hv hf)).trans
      (split_iff.trans ((and_iff_right hv).trans (and_iff_right hf))))))))
end

theorem bit_sym : RawBit K x y p ↔ RawBit K y x p :=
  or_congr eq_comm or_comm

def ReflexiveGraph (t F : ZFSet.{u}) :=
  F ⊆ prod t t ∧ (∀ x ∈ t, pair x x ∈ F) ∧
  ∀ x ∈ t, ∀ y ∈ t, pair x y ∈ F ↔ pair y x ∈ F

variable (P : InternalForcing M) (B : GroundZF M)
include B in
theorem graph_names (ht : t ∈ M) (hk : K ∈ M) :
    ∃ R H : Code P, ReadsTable P (guest M t P.carrier K) R ∧
      ReadsTable P (host M t P.carrier) H ∧
      ∀ {G : Set P.Conditions}, Generic P G →
        ReflexiveGraph t (R.get G) ∧
        (∀ x ∈ t, ∀ y ∈ t, x ∈ y → (pair x y ∈ R.get G ↔ ∃ p ∈ G, pair (pair x y) p.val ∈ K)) ∧
        (∀ a ∈ prod t t, a ∈ H.get G ↔ ∃ p ∈ G, HostBit M a p.val) := by
  have W := ground_space P B
  have m := W.prod ht ht
  obtain ⟨R,r⟩ := reify P B m (guest_mem W ht P.carrier_mem hk) rel_sub
  obtain ⟨H,h⟩ := reify P B m (host_mem W ht P.carrier_mem) rel_sub
  refine ⟨R,H,r,h,?_⟩
  intro G hG
  have edge (x y : ZFSet.{u}) (hx : x ∈ t) (hy : y ∈ t) :
      pair x y ∈ R.get G ↔ ∃ p ∈ G, RawBit K x y p.val :=
    (r hG _).trans (exists_congr fun p => and_congr_right fun _ => guest_bit W ht hx hy p.property)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro a ha
    obtain ⟨p,_,k⟩ := (r hG a).mp ha
    exact (rel_pair.mp k).1
  · intro x hx
    obtain ⟨p,hp⟩ := hG.nonempty
    exact (edge _ _ hx hx).mpr ⟨p,hp,.inl rfl⟩
  · intro x hx y hy
    rw [edge x y hx hy,edge y x hy hx]
    exact exists_congr fun _ => and_congr_right fun _ => bit_sym
  · intro x hx y hy hxy
    rw [edge x y hx hy]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    have ne : x ≠ y := by rintro rfl; exact mem_asymm hxy hxy
    simp only [RawBit,ne,hxy,mem_asymm hxy,false_or,true_and,false_and,or_false]
  · intro a ha
    exact (h hG a).trans (exists_congr fun p => and_congr_right fun _ =>
      rel_pair.trans ((and_iff_right ha).trans (and_iff_right p.property)))

end MixedBV.Ground.Relative.Native.Signed
end
