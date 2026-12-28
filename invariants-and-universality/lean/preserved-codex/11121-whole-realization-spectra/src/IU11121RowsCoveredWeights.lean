import IU11121RowsErrorPropagation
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

theorem one_node_cover (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {f₀ f₁ : V.obj} {k : Iℕ V}
    (nd : Node V.toSets κ N s k.val) (cr : Creature V.toSets κ Φ N k.val n g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k.val v ∧ V.app v k.val = w)
    (mf : V.Map f T V.omega) (m₀ : V.Map f₀ T V.omega) (m₁ : V.Map f₁ T V.omega)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) α.val)
    (b₀ : ∀ v, V.mem v T → V.sub (V.app f₀ v) β.val)
    (b₁ : ∀ v, V.mem v T → V.sub (V.app f₁ v) γ.val)
    (sp : Space V (arity V.toSets κ N k.val) F)
    (cover : ∀ v, Child V.toSets κ N T s k.val v →
      number V (V.app f v) ≤ number V (V.app f₀ v) + number V (V.app f₁ v)) :
    ∃ X Y Z, WordTickets V κ N T f s k.val X ∧ WordTickets V κ N T f₀ s k.val Y ∧
      WordTickets V κ N T f₁ s k.val Z ∧ TicketSet V P α.val X ∧
      TicketSet V P β.val Y ∧ TicketSet V P γ.val Z ∧
      weightBelow V X g ≤ weightBelow V Y g + weightBelow V Z g := by
  obtain ⟨X,A,wx,tx,_,cx,fa,ex⟩ := node_tickets std sc nd cr pos bd α.finite sp
  obtain ⟨Y,B,wy,ty,_,cy,fb,ey⟩ := node_tickets std sc nd cr pos b₀ β.finite sp
  obtain ⟨Z,C,wz,tz,_,cz,fc,ez⟩ := node_tickets std sc nd cr pos b₁ γ.finite sp
  refine ⟨X,Y,Z,wx,wy,wz,tx,ty,tz,?_⟩
  rw [ex,ey,ez,← add_mul]
  exact mul_le_mul_of_nonneg_right (ticket_cover mf m₀ m₁ cx cy cz fa fb fc cover) (ProductSpace.N.nonneg _)

theorem error_cover (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {f₀ f₁ : V.obj} {k : Iℕ V}
    (nd : Node V.toSets κ N s k.val) (cr : Creature V.toSets κ Φ N k.val n g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k.val v ∧ V.app v k.val = w)
    (mf : V.Map f T V.omega) (m₀ : V.Map f₀ T V.omega) (m₁ : V.Map f₁ T V.omega)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) α.val)
    (b₀ : ∀ v, V.mem v T → V.sub (V.app f₀ v) β.val)
    (b₁ : ∀ v, V.mem v T → V.sub (V.app f₁ v) β.val)
    (sp : Space V (arity V.toSets κ N k.val) F)
    (cover : ∀ v, Child V.toSets κ N T s k.val v →
      number V (V.app f v) ≤ number V (V.app f₀ v) + number V (V.app f₁ v) + δ) :
    ∃ X Y Z, WordTickets V κ N T f s k.val X ∧ WordTickets V κ N T f₀ s k.val Y ∧
      WordTickets V κ N T f₁ s k.val Z ∧ TicketSet V P α.val X ∧
      TicketSet V P β.val Y ∧ TicketSet V P β.val Z ∧
      weightBelow V X g ≤ weightBelow V Y g + weightBelow V Z g + number V F * δ := by
  obtain ⟨a,ma,ev⟩ := add_weight m₁ δ
  have ba (v) (mv : V.mem v T) : V.sub (V.app a v) (β+δ).val := by
    rw [ev _ mv]
    exact ProductSpace.N.sub.mp (add_le_add_left ((at_most_num
      (finite_num V (m₁.2 _ mv).1) β).mp (sub_bound (b₁ _ mv))) _)
  obtain ⟨X,Y,H,wx,wy,wh,tx,ty,_,h⟩ := one_node_cover std sc nd cr pos mf m₀ ma bd b₀ ba sp
    (fun v ch => by rw [ev _ ch.1,number_val,← add_assoc];exact cover v ch)
  obtain ⟨u,mu,fix⟩ := fixed_map δ.num T
  obtain ⟨H',Z,E,wh',wz,_,_,tz,te,h'⟩ := one_node_cover std sc nd cr pos ma m₁ mu ba b₁
    (γ:=δ) (fun _ m => by rw [fix _ m];exact fun _ l => l) sp
    (fun v ch => by rw [ev _ ch.1,fix _ ch.1,number_val,number_val])
  have eq : H' = H := V.laws.ext _ _ fun z => (wh' z).trans (wh z).symm
  subst H'
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  have wb := weight_bound (finite_num V (arity_number sc κ nd.1)) sp δ.finite (ticket_sub te pf) cr.2.2.1
  rw [number_val] at wb
  refine ⟨X,Y,Z,wx,wy,wz,tx,ty,tz,?_⟩
  rw [add_assoc]
  exact h.trans (add_le_add_right (h'.trans (add_le_add_right wb _)) _)

end
end IU11121.Spectra.FreshRows
