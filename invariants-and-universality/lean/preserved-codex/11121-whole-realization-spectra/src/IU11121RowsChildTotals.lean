import IU11121RowsTallyMatrix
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def ChildrenAt (V : ZFCModel.{0}) (κ : Measured.Kind) (N T s k A : V.obj) :=
  ∀ v, V.mem v A ↔ Child V.toSets κ N T s k v

theorem child_set (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w) :
    ∃ A, ChildrenAt V κ N T s k A ∧ FiniteSet V A := by
  obtain ⟨A,fd,fa⟩ := fork_domain std sc T P s κ nd.1
  exact ⟨A,fun v => (fd _).trans ⟨And.left,fun c => ⟨c,(pos _).mpr ⟨v,c,rfl⟩⟩⟩,fa⟩

theorem child_totals (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (cr : Creature V.toSets κ Φ N k n g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w)
    (ch : ChildrenAt V κ N T s k A) (fa : FiniteSet V A)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) β.val)
    (sp : Space V (arity V.toSets κ N k) F) :
    ∃ (X : V.obj) (t : Iℕ V), WordTickets V κ N T f s k X ∧ FiniteSet V X ∧
      Tally V A (amountAt V f) t ∧ weightBelow V X g = t * internalExp 2 (number V g) ∧
      weightBelow V X g ≤ number V F * β := by
  obtain ⟨X,Y,wx,ts,fx,cy,_,eq⟩ := node_tickets std sc nd cr pos bd β.finite sp
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  have cap := weight_bound (finite_num V (arity_number sc κ nd.1)) sp β.finite
    (ticket_sub ts pf) cr.2.2.1
  rw [number_val] at cap
  refine ⟨X,_,wx,fx,?_,eq,cap⟩
  apply tally_tickets fa (β:=β)
  · intro v mv
    have t := ((ch _).mp mv).1
    exact (amount_bound mf t _).mpr (bd _ t)
  intro z
  rw [cy]
  constructor
  · rintro ⟨v,i,cv,_,mi,e⟩
    refine ⟨v,i,(ch _).mpr cv,?_,e⟩
    rw [amountAt,num_recover (mf.2 _ cv.1).1]
    exact mi
  rintro ⟨v,i,mv,mi,e⟩
  have cv := (ch _).mp mv
  have w := (pos _).mpr ⟨v,cv,rfl⟩
  rw [amountAt,num_recover (mf.2 _ cv.1).1] at mi
  exact ⟨v,i,cv,(cr.2.2.2.2.1 _ w).2,mi,e⟩

theorem child_count (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (cr : Creature V.toSets κ Φ N k n g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w)
    (ch : ChildrenAt V κ N T s k A) (fa : FiniteSet V A)
    (sp : Space V (arity V.toSets κ N k) F) :
    number V A * internalExp 2 (number V g) ≤ number V F := by
  obtain ⟨R,rr⟩ := V.relate T V.omega (V.env (1:Iℕ V).val) (fun z => z 1 = z 2) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (fun _ _ => ⟨_,(1:Iℕ V).num,rfl⟩)
  have e (v) (mv : V.mem v T) : V.app f v = (1:Iℕ V).val := ev _ mv
  obtain ⟨_,t,_,_,tt,eq,cap⟩ := child_totals std sc nd cr pos ch fa mf
    (β:=1) (by intro v m;rw [e _ m];exact fun _ l => l) sp
  have val : t = number V A * 1 := tally_unique tt (tally_congr (tally_const fa 1)
    (by intro v m;rw [amountAt,e _ ((ch _).mp m).1,number_val]))
  rw [eq,val,mul_one,mul_one] at cap
  exact cap

end
end IU11121.Spectra.FreshRows
