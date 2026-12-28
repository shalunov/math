import IU1772PlacementHereditary
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def enlarged (M t O H j K C : ZFSet.{u}) (xs : List ZFSet.{u}) : List ZFSet.{u} :=
  j :: K :: C :: pairSep (StepLe M O) C C :: guest M t C K :: pull M (prod t t) C H :: xs

theorem contains_more {xs : List ZFSet.{u}} :
    Hulls.Contains U (enlarged M t O H j K C xs ++ [T]) ↔
      config M t (bundle xs) O H j K C ⊆ U ∧ T ∈ U := by
  constructor
  · intro q
    exact ⟨fun _ l => q _ (List.mem_append.mpr (.inl
      (bundled.mp (show _ ∈ bundle (enlarged M t O H j K C xs) from l)))),
      q _ (List.mem_append.mpr (.inr (.head _)))⟩
  rintro ⟨s,k⟩ x m
  rcases List.mem_append.mp m with b|b
  · exact s (bundled.mpr b)
  exact (List.mem_singleton.mp b).symm ▸ k

theorem chain_exists (W : Space N) (om : O ∈ N) (o : Digits O) (c : Language N O C)
    (ar : Arithmetic N n t) (st : Stable N χ) (tc : t ∈ χ)
    (idx : Indexed N (sectionH N χ)) (tb : Tables N (sectionH N χ))
    (tr : TrueTrims N n t e T) (hits : HitsClubs M N n t e T)
    (je : j ∈ e) (tm : T ∈ N) (jm : j ∈ N)
    {xs : List ZFSet.{u}} (p : Hulls.Contains (sectionH N χ) (xs ++ [T])) :
    ∃ F ∈ sectionH N χ, Quality N O C n t (sectionH N χ) (bundle xs) T j F := by
  obtain ⟨R,A,d,q⟩ := Elementary.prepare W ar st tc idx.1 tb p
  obtain ⟨F,_,fu,u⟩ := Stations.build W ar st tc idx d hits tr je tm jm
  exact ⟨_,fu,qualifies W o om c idx.1 u d
    (fun _ l => q _ (List.mem_append.mpr (.inl (bundled.mp l))))
    (q _ (List.mem_append.mpr (.inr (.head _))))⟩

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e

include lbl in
theorem growing_params (c : Capacity M n t e) (u : Fits M e D₁) (sub : M ⊆ N)
    (st : Stable N χ) (lc : L ∈ χ) (je : j ∈ e) (k : K ∈ books M D₁ t)
    (cm : C ∈ M) (s : C ⊆ D₁)
    (p : Hulls.Contains (sectionH N χ) (parameters (e := e) d₀ hi hn ht hy ∅ Z)) :
    Hulls.Contains (sectionH N χ) (Ψ j K C A₁ ++ [Z]) := by
  obtain ⟨a,l⟩ := (contains d₀ hi hn ht hy ∅ Z).mp p
  have m : (A₀).carrier ∈ sectionH N χ := by
    apply a
    rw [bundled]
    simp only [fixed,List.mem_cons]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl trivial)))))))
  exact contains_more.mpr ⟨config_below d₀.space sub st (st.1.1.1.1 _ lc _ lbl.2.2.1)
    c m a (A₀).order_mem (host_mem d₀.space ht (A₀).carrier_mem) je u k cm s,l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
