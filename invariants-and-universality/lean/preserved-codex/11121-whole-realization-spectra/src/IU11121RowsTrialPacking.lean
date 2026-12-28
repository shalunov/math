import IU11121RowsOverPositive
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

def TrialIndex (V : ZFCModel.{0}) (K L I b a A : V.obj) :=
  FunctionBox V K L b ∧ FunctionBox V V.omega b a ∧ V.Map A I a ∧
    ∀ i j n m x y, V.mem i I → V.mem j I → V.mem n V.omega → V.mem m V.omega →
      V.mem x K → V.mem y K →
      V.app (V.app (V.app A i) n) x = V.app (V.app (V.app A j) m) y →
        i = j ∧ n = m ∧ x = y

theorem packing (std : StandardApp V) (small : V.AtMost I V.omega)
    (pair : V.Product V.omega V.omega K) :
    ∃ b a A, TrialIndex V K V.omega I b a A := by
  obtain ⟨B,pr⟩ := V.cartesian V.omega K
  obtain ⟨C,pc⟩ := V.cartesian I B
  obtain ⟨f,mf,inj⟩ := IU11122.pair_count pc small
    (IU11122.pair_count pr (V.refl_bound _) (V.omega_square pair))
  have addr (i n x) (mi : V.mem i I) (mn : V.mem n V.omega) (mx : V.mem x K) :
      V.mem (V.ordered i (V.ordered n x)) C :=
    (pc _).mpr ⟨_,_,mi,(pr _).mpr ⟨_,_,mn,mx,rfl⟩,rfl⟩
  obtain ⟨b,sb⟩ := V.map_space K V.omega
  obtain ⟨a,sa⟩ := V.map_space V.omega b
  obtain ⟨R,rr⟩ := V.relate I a (push V.omega (push K (V.env f)))
    (fun z => ∀ n x, V.mem n (z 2) → V.mem x (z 3) →
      ∃ t u, t = V.ordered n x ∧ u = V.ordered (z 0) t ∧
        V.atPair (z 4) u (V.app (V.app (z 1) n) x)) (by solveTree11121 std)
  obtain ⟨A,mA,read⟩ := select rr (by
    intro i mi
    obtain ⟨S,rs⟩ := V.relate V.omega b (push i (push K (V.env f)))
      (fun z => ∀ x, V.mem x (z 3) → ∃ t u, t = V.ordered (z 0) x ∧
        u = V.ordered (z 2) t ∧ V.atPair (z 4) u (V.app (z 1) x)) (by solveTree11121 std)
    obtain ⟨w,mw,ev⟩ := select rs (by
      intro n mn
      obtain ⟨T,rt⟩ := V.relate K V.omega (push i (push n (V.env f)))
        (fun z => ∃ t u, t = V.ordered (z 3) (z 0) ∧
          u = V.ordered (z 2) t ∧ V.atPair (z 4) u (z 1)) (by sets16410)
      obtain ⟨g,mg,eg⟩ := select rt (by
        intro x mx
        exact ⟨_,(mf.2 _ (addr i n x mi mn mx)).1,_,_,rfl,rfl,
          (mf.2 _ (addr i n x mi mn mx)).2⟩)
      exact ⟨g,(sb _).mpr mg,eg⟩)
    exact ⟨w,(sa _).mpr mw,fun n x mn mx => ev n mn x mx⟩)
  refine ⟨b,a,A,sb,sa,mA,?_⟩
  intro i j n m x y mi mj mn mm mx my eq
  obtain ⟨_,_,rfl,rfl,l⟩ := read i mi n x mn mx
  obtain ⟨_,_,rfl,rfl,r⟩ := read j mj m y mm my
  have e := inj _ _ (addr i n x mi mn mx) (addr j m y mj mm my)
    ((map_at mf l).trans (eq.trans (map_at mf r).symm))
  obtain ⟨ij,t⟩ := ordered_inj (M:=V) e
  exact ⟨ij,ordered_inj (M:=V) t⟩

end
end IU11121.Spectra.FreshRows
