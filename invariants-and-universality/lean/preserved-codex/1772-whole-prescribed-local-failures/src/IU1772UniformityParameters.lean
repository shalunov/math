import IU1772UniformityTower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def bundle : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | a :: xs => insert a (bundle xs)

theorem bundled {xs : List ZFSet.{u}} : x ∈ bundle xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [bundle]
  | cons a xs ih => rw [bundle,mem_insert_iff,List.mem_cons,ih]

theorem bundle_mem (W : Space M) {xs : List ZFSet.{u}} (m : Hulls.Contains M xs)
    (em : (∅ : ZFSet.{u}) ∈ M) : bundle xs ∈ M := by
  induction xs with
  | nil => exact em
  | cons a xs ih => exact insert_mem W (m _ (.head _)) (ih fun _ k => m _ (.tail _ k))
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

def fixed (K : ZFSet.{u}) : List ZFSet.{u} :=
  [n,t,e,(P₀).carrier,(P₀).orderCode,(Q₀).carrier,(Q₀).orderCode,
    (A₀).carrier,(A₀).orderCode,K,request M t (A₀).carrier K,host M t (A₀).carrier,
    trimTable M (P₀).carrier n t e]

theorem params (K R : ZFSet.{u}) :
    parameters (e := e) d₀ hi hn ht hy K R = fixed (e := e) d₀ hi hn ht hy K ++ [R] := rfl

theorem contains (K R : ZFSet.{u}) :
    Hulls.Contains U (parameters (e := e) d₀ hi hn ht hy K R) ↔
      bundle (fixed (e := e) d₀ hi hn ht hy K) ⊆ U ∧ R ∈ U := by
  rw [params]
  constructor
  · intro q
    exact ⟨fun _ l => q _ (List.mem_append.mpr (.inl (bundled.mp l))),
      q _ (List.mem_append.mpr (.inr (.head _)))⟩
  rintro ⟨s,k⟩ x m
  rcases List.mem_append.mp m with b|b
  · exact s (bundled.mpr b)
  exact (List.mem_singleton.mp b).symm ▸ k

include lbl in
theorem ground_inputs (k : K ∈ books M (raw M (A₀).carrier n t e) t) :
    Hulls.Contains M (fixed (e := e) d₀ hi hn ht hy K) := by
  have W := d₀.space
  have he := W.down d₀.bound lbl.2.2.1
  have km := (books_iff.mp k).2.1
  have a : request M t (A₀).carrier K ∈ M := guest_mem W ht (A₀).carrier_mem
    (zero_mem W ht (A₀).carrier_mem km)
  have b := host_mem W ht (A₀).carrier_mem
  have c := trimTable_mem W (P₀).carrier_mem hn ht he
  intro x m
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hn
  · exact ht
  · exact he
  · exact (P₀).carrier_mem
  · exact (P₀).order_mem
  · exact (Q₀).carrier_mem
  · exact (Q₀).order_mem
  · exact (A₀).carrier_mem
  · exact (A₀).order_mem
  · exact km
  · exact a
  · exact b
  exact c

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
