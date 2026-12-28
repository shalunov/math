import IU11121RowsTicketCover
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

theorem mask_self (sc : Scale V.toSets Φ N) {k : Iℕ V}
    (cr : Creature V.toSets κ Φ N k.val n g P) :
    Check V.toSets κ N k.val g g := by
  cases κ with
  | star =>
    exact (star_check sc k).mpr ⟨cr.2.2.1,fun _ h => h,le_add_of_nonneg_right (ProductSpace.N.nonneg _)⟩
  | random =>
    exact ⟨cr.2.2.1,fun _ h => h,fun h => (cr.2.2.2.2.2.1 h).2,by simp⟩

theorem node_tickets (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (cr : Creature V.toSets κ Φ N k n g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) b) (bf : FiniteSet V b)
    (sp : Space V (arity V.toSets κ N k) F) :
    ∃ X A, WordTickets V κ N T f s k X ∧ TicketSet V P b X ∧ FiniteSet V X ∧
      ChildTickets V κ N T f s k g A ∧ FiniteSet V A ∧
      weightBelow V X g = number V A * internalExp 2 (number V g) := by
  obtain ⟨X,wt,ts⟩ := word_tickets std κ pos bd
  obtain ⟨A,ct⟩ := child_tickets std κ bd N s k g
  have fm := (show Iℕ V from ⟨_,arity_number sc κ nd.1⟩).finite
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  have fx := ticket_fin (fin_sub (finite_space fm sp) pf) bf ts
  obtain ⟨Y,rd⟩ := below_exists V X g
  have eq := ticket_equivalence std sc nd wt ct rd
  have fy := fin_sub fx (show V.sub Y X from fun _ l => ((rd _).mp l).1)
  have fa := finite_of_bound (show V.AtMost A Y from ⟨eq.choose,eq.choose_spec.1,eq.choose_spec.2.1⟩) fy
  refine ⟨X,A,wt,ts,fx,ct,fa,?_⟩
  rw [weight_read rd,(number_eq fa fy).mp eq]

theorem node_split (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {k n : Iℕ V} {f₀ f₁ : V.obj}
    (nd : Node V.toSets κ N s k.val) (cr : Creature V.toSets κ Φ N k.val (n+1).val g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k.val v ∧ V.app v k.val = w)
    (ms : V.mem s T) (localBd : LocalBound V.toSets κ N T f s k.val g)
    (mf : V.Map f T V.omega) (m₀ : V.Map f₀ T V.omega) (m₁ : V.Map f₁ T V.omega)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) b)
    (b₀ : ∀ v, V.mem v T → V.sub (V.app f₀ v) b)
    (b₁ : ∀ v, V.mem v T → V.sub (V.app f₁ v) b)
    (bf : FiniteSet V b) (bp : 0 < number V b)
    (sp : Space V (arity V.toSets κ N k.val) F)
    (enough : number V b ≤ splitFactor k * number V (V.app f s))
    (cover : ∀ v, Child V.toSets κ N T s k.val v →
      number V (V.app f v) ≤ number V (V.app f₀ v) + number V (V.app f₁ v)) :
    ∃ X Y, WordTickets V κ N T f₀ s k.val X ∧ WordTickets V κ N T f₁ s k.val Y ∧
      ∃ m c u : Iℕ V, n ≤ m ∧ m ≤ n+1 ∧
        LocalCredit V κ Φ N g P X k m c ∧ LocalCredit V κ Φ N g P Y k m u ∧
        splitFactor k * (maskFactor k * (number V F * number V (V.app f s))) ≤
          splitFactor k * (c+u) + maskFactor k * (number V F * number V (V.app f s)) := by
  obtain ⟨Z,A,wt,_,fz,ct,fa,eq⟩ := node_tickets std sc nd cr pos bd bf sp
  obtain ⟨X,B,wx,tx,_,cx,fb,ex⟩ := node_tickets std sc nd cr pos b₀ bf sp
  obtain ⟨Y,C,wy,ty,_,cy,fc,ey⟩ := node_tickets std sc nd cr pos b₁ bf sp
  have sub := (local_equivalence std sc nd wt fz (fin_sub bf (bd _ ms)) bd sp).mp
    localBd _ (mask_self sc cr)
  have inc := ticket_cover mf m₀ m₁ ct cx cy fa fb fc cover
  refine ⟨X,Y,wx,wy,measured_split sc cr sp bf bp tx ty ?_ (sub.trans ?_)⟩
  · rw [mul_left_comm (splitFactor k)]
    exact mul_le_mul_of_nonneg_left enough (ProductSpace.N.nonneg _)
  rw [eq,ex,ey,← add_mul]
  exact mul_le_mul_of_nonneg_right inc (ProductSpace.N.nonneg _)

end
end IU11121.Spectra.FreshRows
