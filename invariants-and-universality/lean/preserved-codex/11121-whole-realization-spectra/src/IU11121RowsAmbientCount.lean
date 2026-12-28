import IU11121RowsAmbientCredit
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

theorem ambient_sum {x y d h b e t : Iℕ V}
    (fa : FiniteSet V A) (total : Tally V A (amountAt V f) x)
    (scores : Tally V A (amountAt V u) t)
    (size : number V A * h ≤ d)
    (copies : ∀ v, V.mem v A → amountAt V g v * d = y*h)
    (estimate : ∀ v, V.mem v A → amountAt V f v * b ≤ amountAt V g v * (amountAt V u v + e)) :
    x * (d*b) ≤ y * (t*h + d*e) := by
  calc
    _ ≤ (t + number V A * e) * (y*h) := by
      apply tally_le (tally_scale total (d*b)) (tally_scale (tally_add scores (tally_const fa e)) (y*h))
      intro v m
      calc
        _ = (amountAt V f v * b) * d := by ring
        _ ≤ (amountAt V g v * (amountAt V u v + e)) * d :=
          mul_le_mul_of_nonneg_right (estimate _ m) (ProductSpace.N.nonneg _)
        _ = _ := by rw [← copies _ m];ring
    _ = y*(t*h+(number V A*h)*e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right size (ProductSpace.N.nonneg _)) _)
      (ProductSpace.N.nonneg _)

theorem ambient_step_bound {x y d h b e t k u : Iℕ V}
    (prev : x * (d*b) ≤ y * (t*h + d*e))
    (lower : maskFactor k * (t*h) ≤ u + 2*(d*b)) :
    x * (maskFactor k * (d*b)) ≤ y * (u + nextError k d b e) := by
  calc
    _ = maskFactor k * (x * (d*b)) := by ring
    _ ≤ maskFactor k * (y * (t*h + d*e)) :=
      mul_le_mul_of_nonneg_left prev (ProductSpace.N.nonneg _)
    _ = y*(maskFactor k * (t*h) + maskFactor k * (d*e)) := by ring
    _ ≤ y*(u + 2*(d*b) + maskFactor k * (d*e)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left lower _) (ProductSpace.N.nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (ProductSpace.N.nonneg _)
      exact (le_add_of_nonneg_right (a:=u + 2*(d*b) + maskFactor k * (d*e))
        (ProductSpace.N.nonneg (2*(d*b)))).trans_eq (by unfold nextError;ring)

theorem ambient_select (std : StandardApp V) {k b e : Iℕ V}
    (ct : AmbientCount V κ N p T B f g l)
    (ch : ChildrenAt V κ N T s k.val A)
    (lvl : ∀ v, V.mem v T → Node V.toSets κ N v (k+1).val → ∃ x y u,
      V.atPair f v x ∧ V.atPair g v y ∧ AmbientCredit V κ Φ N p B l v x y b.val e.val u) :
    ∃ u, V.Map u T V.omega ∧ (∀ v, V.mem v T → V.sub (V.app u v) b.val) ∧
      ∀ v, V.mem v A → Survives V κ Φ N p B l v (V.app u v) b.val ∧
        amountAt V f v * b ≤ amountAt V g v * (amountAt V u v + e) := by
  obtain ⟨r,hr⟩ := V.relate T V.omega (push A (push f (push g (push Φ (push N
    (push p (push B (push l (push b.val (V.env e.val))))))))))
    (fun z => V.sub (z 1) (z 10) ∧ (V.mem (z 0) (z 2) → ∃ x y,
      V.atPair (z 3) (z 0) x ∧ V.atPair (z 4) (z 0) y ∧
      AmbientCredit V κ (z 5) (z 6) (z 7) (z 8) (z 9) (z 0) x y (z 10) (z 11) (z 1)))
    (by repeat' first | apply dAmbientCredit std | apply D.sub | apply D.imp | apply D.both |
          apply D.some | apply D.atPair | apply D.atom)
  change V.Rel T V.omega r (fun v u => V.sub u b.val ∧ (V.mem v A → ∃ x y,
    V.atPair f v x ∧ V.atPair g v y ∧ AmbientCredit V κ Φ N p B l v x y b.val e.val u)) at hr
  obtain ⟨u,mu,ev⟩ := select hr (by
    intro v m
    by_cases mv : V.mem v A
    · obtain ⟨x,y,w,mx,my,credit⟩ := lvl _ m (by rw [next_val];exact ((ch _).mp mv).2.1)
      exact ⟨w,credit.1,credit.2.1,fun _ => ⟨x,y,mx,my,credit⟩⟩
    exact ⟨V.empty,V.laws.infinity.1.1,fun _ m => (V.laws.empty_spec _ m).elim,
      fun h => (mv h).elim⟩)
  refine ⟨u,mu,fun _ m => (ev _ m).1,?_⟩
  intro v mv
  have m := ((ch _).mp mv).1
  obtain ⟨x,y,hx,hy,good⟩ := (ev _ m).2 mv
  rw [← map_at ct.good hx,← map_at ct.all hy,← num_recover (ct.good.2 _ m).1,
    ← num_recover (ct.all.2 _ m).1,← num_recover (mu.2 _ m).1] at good
  have a := (ambient_credit_iff (b:=b) (e:=e) (x:=amountAt V f v)
    (y:=amountAt V g v) (u:=amountAt V u v)).mp good
  refine ⟨?_,a.2.2⟩
  rw [← num_recover (mu.2 _ m).1]
  exact a.2.1

end
end IU11121.Spectra.FreshRows
