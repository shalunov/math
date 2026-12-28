import IU11121RowsTallyProduct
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

def Units (V : ZFCModel.{0}) (I f X : V.obj) :=
  ∀ z, V.mem z X ↔ ∃ i b x, V.mem i I ∧ V.atPair f i b ∧ V.mem x b ∧ z = V.ordered i x

def UnitTotal (V : ZFCModel.{0}) (I f n : V.obj) :=
  ∃ X, Units V I f X ∧ NumberGraph V X n

theorem dUnitTotal (V : ZFCModel.{0}) (I f n : Nat) :
    V.D (fun z => UnitTotal V (z I) (z f) (z n)) := by
  unfold UnitTotal Units
  repeat' first | apply dNumberGraph | apply D.orderedEq | apply D.atPair | apply D.atom | apply D.both | apply D.every | apply D.iff | apply D.some

def amountAt (V : ZFCModel.{0}) (f i : V.obj) := number V (V.app f i)

def unitTotal (V : ZFCModel.{0}) (I f : V.obj) : Iℕ V := by
  classical
  exact if h : ∃ X, Units V I f X then number V h.choose else 0

theorem unit_total_eq (h : Units V I f X) : unitTotal V I f = number V X := by
  unfold unitTotal
  have H : ∃ X, Units V I f X := ⟨X,h⟩
  rw [dite_eq_left H]
  exact congrArg (number V) (V.laws.ext _ _ fun _ => (H.choose_spec _).trans (h _).symm)

theorem unit_tally (fi : FiniteSet V I) (mf : V.Map f I V.omega) :
    Tally V I (amountAt V f) (unitTotal V I f) ∧ UnitTotal V I f (unitTotal V I f).val := by
  obtain ⟨b,bd⟩ := numeric_image_bound fi mf
  obtain ⟨P,pr⟩ := V.cartesian I b.val
  obtain ⟨X,rd⟩ := V.cut P (push I (V.env f))
    (fun z => ∃ i d x, V.mem i (z 1) ∧ V.atPair (z 2) i d ∧ V.mem x d ∧ z 0 = V.ordered i x)
    (by sets16410)
  have bound (i) (mi : V.mem i I) : amountAt V f i ≤ b := by
    rw [amountAt,ProductSpace.N.sub,num_recover (mf.2 _ mi).1]
    exact (ord_mem V.omega_ord b.num).1 _ (bd _ mi)
  have units : Units V I f X := by
    intro z
    refine (rd _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,d,x,mi,fd,mx,rfl⟩ := h
    change V.atPair f i d at fd
    rw [← map_at mf fd] at mx
    exact (pr _).mpr ⟨i,x,mi,(ord_mem V.omega_ord b.num).1 _ (bd _ mi) _ mx,rfl⟩
  have fx := fin_sub (finite_prod fi b.finite pr) (show V.sub X P from fun _ h => ((rd _).mp h).1)
  rw [unit_total_eq units]
  refine ⟨tally_tickets fi bound ?_,X,units,(number_graph fx).mpr rfl⟩
  intro z
  rw [units]
  constructor
  · rintro ⟨i,d,x,mi,fd,mx,e⟩
    refine ⟨i,x,mi,?_,e⟩
    rw [amountAt,num_recover (mf.2 _ mi).1,map_at mf fd]
    exact mx
  rintro ⟨i,x,mi,mx,e⟩
  rw [amountAt,num_recover (mf.2 _ mi).1] at mx
  exact ⟨i,_,x,mi,(mf.2 _ mi).2,mx,e⟩

theorem unit_read (fi : FiniteSet V I) (mf : V.Map f I V.omega) :
    UnitTotal V I f n ↔ n = (unitTotal V I f).val := by
  constructor
  · rintro ⟨X,u,mn,h⟩
    rw [unit_total_eq u]
    exact (number_graph (show FiniteSet V X from ⟨n,mn,h⟩)).mp ⟨mn,h⟩
  rintro rfl
  exact (unit_tally fi mf).2

theorem amount_bound (mf : V.Map f I V.omega) (mi : V.mem i I) (d : Iℕ V) :
    amountAt V f i ≤ d ↔ V.sub (V.app f i) d.val := by
  rw [amountAt,ProductSpace.N.sub,num_recover (mf.2 _ mi).1]

end
end IU11121.Spectra.FreshRows
