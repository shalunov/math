import GraphStar1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

structure Column (C : Comparison P O H) (J F A q K : ZFSet.{u}) : Prop where
  support : Support M c b a A
  lands : ∀ i z, pair i z ∈ A → Lands M z K
  clear : ∀ i x, Paint A i x K → ¬ BlockedAt A i K
  permits : ∀ i x, Paint A i x K → ImagePermit C F J i x K q

theorem Column.target (h : Column C J F A q K) (t : Paint A i x z) : z = K := by
  have a := h.lands _ _ t
  rcases a with ⟨_,_,_,_,rfl,e⟩|e
  · exact (image_inj e).2
  exact (image_ne_ban e).elim

theorem Column.ready (h : Column C J F A q K) : ReadyList C J A q := by
  intro i x z m
  obtain rfl := h.target m
  exact (h.permits _ _ m).2.2

theorem Column.lower (h : Column C J F A q K) (l : pair p q ∈ P.locked.orderCode) :
    Column C J F A p K := by
  refine ⟨h.support,h.lands,h.clear,?_⟩
  intro i x m
  obtain ⟨x,y,z⟩ := h.permits _ _ m
  exact ⟨x,y.lower (P := P) l,z.lower l⟩

theorem Column.allowed (h : Column C J F A q K) (t : pair i D ∈ A) (m : K ∈ d) :
    Admits C F J i D q d := by
  rcases h.lands _ _ t with ⟨x,_,_,_,rfl,rfl⟩|rfl
  · exact .inr ⟨x,(Paint.typed h.support t).2.1,_,m,rfl,h.permits _ _ t⟩
  exact .inl ⟨_,m,rfl⟩

def CrossSign (P : Plain M a b c) (J i x y K z p : ZFSet.{u}) (l : Prop) :=
  (x ∈ y → EitherSign P J i x y z p l) ∧ (y ∈ x → EitherSign P J i y x K p l)

def Shading (P : Plain M a b c) (J A K q d e r Y : ZFSet.{u}) :=
  ∀ i x y z, Paint A i x K → Paint r i y z →
    CrossSign P J i x y K z (Front M i q d e r) (z ∈ Y)

include B in
theorem EitherSign.star {l : Prop} (t : EitherSign P J i x y w (Front M i q d e r) l)
    (k : GView C q d e r) (im : i ∈ M) (fm : f ∈ M) (gm : g ∈ M) (um : u ∈ M)
    (h : Induces f g d e) (a : r ⊆ u) :
    EitherSign P J i x y w (Front M i q f g u) l := by
  have z := P.locked.refl ⟨q,k.base⟩
  exact ⟨fun m => (t.1 m).monotone z h (trunc_mono M i a) fm gm (trunc_in B im um) B,
    fun m => (t.2 m).monotone z h (trunc_mono M i a) fm gm (trunc_in B im um) B⟩

theorem EitherSign.iff {l k : Prop} (t : EitherSign P J i x y w p l)
    (e : k ↔ l) : EitherSign P J i x y w p k :=
  ⟨fun m => t.1 (e.mp m),fun m => t.2 (fun a => m (e.mpr a))⟩

end IU1634.Internal
