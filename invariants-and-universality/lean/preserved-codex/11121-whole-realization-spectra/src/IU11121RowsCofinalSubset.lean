import IU11121RowsClusterSubset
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

def Eventual (V : ZFCModel.{0}) (X R A : V.obj) :=
  ∃ n, V.mem n V.omega ∧ ∀ j p, V.mem j V.omega → V.sub n j → V.mem p X → V.atPair R j p → V.mem p A

variable {R : V.obj}
theorem cofinal_ultra {F : V.obj → V.obj → Prop} (rel : V.Rel V.omega X R F)
    (total : ∀ j, V.mem j V.omega → ∃ p, V.mem p X ∧ F j p) :
    ∃ G, Ultra V X G ∧ ∀ A, V.mem A G → ∀ i, V.mem i V.omega →
      ∃ j p, V.mem j V.omega ∧ V.sub i j ∧ V.mem p X ∧ F j p ∧ V.mem p A := by
  obtain ⟨L,rd⟩ := V.cut (V.power X) (push X (V.env R))
    (fun z => Eventual V (z 1) (z 2) (z 0)) (by unfold Eventual;repeat' first | apply D.some | apply D.both | apply D.every | apply D.imp | apply D.atPair | apply D.atom | apply liftatom | apply tIndex | apply tOmega)
  have read (A) : V.mem A L ↔ V.sub A X ∧ Eventual V X R A :=
    (rd _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have pr : Proper V X L := by
    refine ⟨(read _).mpr ⟨fun _ l => l,_,V.laws.infinity.1.1,fun _ _ _ _ m _ => m⟩,?_,?_⟩
    · intro A ma
      obtain ⟨ax,i,mi,ev⟩ := (read _).mp ma
      obtain ⟨p,mp,h⟩ := total i mi
      exact ⟨ax,p,ev i p mi (fun _ l => l) mp ((rel.2 _ _ mi mp).mpr h)⟩
    intro A B C ma mb cx h
    obtain ⟨_,i,mi,ai⟩ := (read _).mp ma
    obtain ⟨_,j,mj,bj⟩ := (read _).mp mb
    let a : Iℕ V := ⟨i,mi⟩
    let b : Iℕ V := ⟨j,mj⟩
    refine (read _).mpr ⟨cx,_,(a+b).num,?_⟩
    intro n p mn le mp rp
    have il : V.sub i (a+b).val := ProductSpace.N.sub.mp (le_add_of_nonneg_right (a:=a) (ProductSpace.N.nonneg b))
    have jl : V.sub j (a+b).val := ProductSpace.N.sub.mp (le_add_of_nonneg_left (a:=b) (ProductSpace.N.nonneg a))
    exact h p (ai n p mn (join_sub (V:=V) il le) mp rp) (bj n p mn (join_sub (V:=V) jl le) mp rp)
  obtain ⟨G,lg,pf⟩ := ultra pr
  refine ⟨G,pf,?_⟩
  intro A ma i mi
  obtain ⟨B,bd⟩ := difference V.laws X A
  by_contra! no
  have mb : V.mem B G := by
    apply lg
    refine (read _).mpr ⟨fun _ h => ((bd _).mp h).1,i,mi,?_⟩
    intro j p mj le mp rp
    exact (bd _).mpr ⟨mp,no j p mj le mp ((rel.2 _ _ mj mp).mp rp)⟩
  have mem := pf.1.2.2 _ _ V.empty ma mb (fun _ h => (V.laws.empty_spec _ h).elim)
    (fun _ l h => (((bd _).mp h).2 l).elim)
  obtain ⟨x,mx⟩ := (pf.1.2.1 _ mem).2
  exact V.laws.empty_spec x mx

theorem cofinal_subset {F : V.obj → V.obj → Prop} (rel : V.Rel V.omega X R F)
    (total : ∀ j, V.mem j V.omega → ∃ p, V.mem p X ∧ F j p) (J : V.obj) :
    ∃ q, V.sub q J ∧ ∀ u, FiniteSubset V.toSets u J → ∀ i, V.mem i V.omega →
      ∃ j p, V.mem j V.omega ∧ V.sub i j ∧ V.mem p X ∧ F j p ∧
        ∀ t, V.mem t u → (V.mem t p ↔ V.mem t q) := by
  obtain ⟨G,pf,meet⟩ := cofinal_ultra rel total
  obtain ⟨q,sq,sel⟩ := cluster_subset pf J
  refine ⟨q,sq,?_⟩
  intro u fu i mi
  obtain ⟨A,ma,h⟩ := sel u fu
  obtain ⟨j,p,mj,le,mp,e,ap⟩ := meet A ma i mi
  exact ⟨j,p,mj,le,mp,e,h _ ap⟩

end
end IU11121.Spectra.FreshRows
