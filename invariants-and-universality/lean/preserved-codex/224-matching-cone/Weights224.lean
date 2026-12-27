import J821Thin
import IU863Dyadic
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

variable {m n k L : N M} {l : Fn M}

theorem sized {F : N M → Real M → Prop} (d : ChoiceDef M F)
    {i j : Γ → N M} (a : Num A i) (b : Num A j) :
    Num A (fun t => size (F (i t)) (j t)) := by
  apply countD (P:=fun t => slice (F (i t)) (j t))
  apply D.exR
  let x := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD x b.up.up)).and (d a.up.up x)

theorem costD (h : Inside l) (k L : N M) {i : Γ → N M} (a : Num A i) :
    Num A (fun t => IU863.cost l k (i t) L) := by
  obtain ⟨_,rfl⟩ := h.repr
  unfold IU863.cost IU863.pow2
  fx

theorem pieceCount (x : Real M) (h : n ≤ L) (k : N M) :
    stretch (size (fun y => Agree y x n) L) k =
      IU863.pow2 (plus k (IU863.rem L n)) := by
  let P := fun y => Agree y x n
  have d : Region M P := fun a => agreeD a (RV.const _) (Num.const _)
  have t : Local n P := fun _ _ a b i hi => (a i hi).symm.trans (b i hi)
  have one : size P n = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl x n)
    exact fun w => ⟨fun ⟨y,e,r⟩ => e.trans (cyl_eq r),fun e => ⟨x,e,fun _ _ => rfl⟩⟩
  have e := size_scale d t (IU863.rem L n)
  rw [comm n,IU863.rem_spec h,one] at e
  change stretch (size P L) _ = pow _
  rw [e,pow,comm k,stretch_assoc]

theorem scaleCost (h : Inside l) (k a : N M) (q : ∀ i, i < m → l i ≤ L) :
    IU863.cost l k m (plus L a) = stretch (IU863.cost l k m L) a := by
  apply D.ind (r:=fun j => (∀ i, i < j → l i ≤ L) →
    IU863.cost l k j (plus L a) = stretch (IU863.cost l k j L) a) _ _ _ m q
  · apply D.imp
    · obtain ⟨_,rfl⟩ := h.repr; fd
    exact (costD h _ _ (Num.norm (V.root M))).eq
      (stretchD (costD h _ _ (Num.norm (V.root M))) (Num.const _))
  · intro _; rw [IU863.cost_zero h,IU863.cost_zero h,zero_stretch]
  intro j ih b
  have v := b _ (next j)
  have e : IU863.rem (plus L a) (l j) = plus (IU863.rem L (l j)) a := by
    apply cancel (a:=l j)
    rw [comm (l j),IU863.rem_spec (ll v (leP _ _)),← add_assoc,comm (l j),IU863.rem_spec v]
  rw [IU863.cost_step h,IU863.cost_step h,ih (fun i r => b i (trans r (next _))),
    stretch_add,e,← add_assoc]
  exact congrArg (plus _) (stretch_assoc 1 _ _)

theorem unionSize {P Q R : Real M → Prop} (p : Region M P) (q : Region M Q)
    (r : Region M R) (n : N M) (e : ∀ x, R x → P x ∨ Q x) :
    size R n ≤ plus (size P n) (size Q n) := by
  apply union_count (size_card r n) (size_card p n) (size_card q n)
    (slice_local p n) (slice_local q n)
  rintro w ⟨x,h,a⟩
  exact (e x a).elim (fun u => .inl ⟨x,h,u⟩) (fun u => .inr ⟨x,h,u⟩)

end Joined224
