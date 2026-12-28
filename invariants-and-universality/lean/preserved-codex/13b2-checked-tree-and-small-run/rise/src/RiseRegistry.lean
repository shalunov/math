import RiseRecords
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}

theorem dTile (V : ZFCModel.{0}) (P L A J i b F : Nat) :
    V.D (fun s => Tile V (s P) (s L) (s A) (s J) (s i) (s b) (s F)) := by
  obtain ⟨_,t⟩ := (show Uniform (fun M s => Tile M (s P) (s L) (s A) (s J) (s i) (s b) (s F)) by
    unfold Tile
    repeat first | apply frontF | apply masterF | apply cutF | apply memF | apply con | apply exF)
  exact ⟨_,t V⟩

theorem dRecorded (V : ZFCModel.{0}) (P L A J W B z : Nat) :
    V.D (fun s => Recorded V (s P) (s L) (s A) (s J) (s W) (s B) (s z)) := by
  unfold Recorded Record
  repeat first | apply dTile | apply ZFCModel.D.orderedEq | apply ZFCModel.D.sub | apply ZFCModel.D.atom
               | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem dMarch (V : ZFCModel.{0}) (P L J w x y : Nat) :
    V.D (fun s => March V (s P) (s L) (s J) (s w) (s x) (s y)) := by
  unfold March Record MoveTo Carries ListedIn DenseOn Bank13B2.Prefix
  repeat first | apply ZFCModel.D.orderedEq | apply ZFCModel.D.sub | apply ZFCModel.D.atom
               | apply ZFCModel.D.both | apply ZFCModel.D.some | apply ZFCModel.D.atPair
               | apply ZFCModel.D.succEq | apply ZFCModel.D.iff | apply ZFCModel.D.imp
               | apply ZFCModel.D.every

theorem registry (V : ZFCModel.{0}) (P L A J B : V.obj) :
    ∃ S, ∀ x, V.mem x S ↔ Recorded V P L A J V.omega B x := by
  obtain ⟨U,u⟩ := V.cartesian P (V.power B)
  obtain ⟨T,t⟩ := V.cartesian J U
  obtain ⟨K,k⟩ := V.cartesian V.omega T
  obtain ⟨S,r⟩ := V.cut K (push P (push L (push A (push J (push V.omega (V.env B))))))
    (fun s => Recorded V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) (by apply dRecorded)
  refine ⟨S,fun x => (r x).trans ⟨fun z => z.2,fun z => ⟨?_,z⟩⟩⟩
  obtain ⟨_,_,_,_,⟨_,_,rfl,rfl,rfl⟩,m,l,i,_,_,c,g,_⟩ := z
  exact (product_entry k _ _).mpr ⟨m,(product_entry t _ _).mpr ⟨i,
    (product_entry u _ _).mpr ⟨((c _).mp g.1).1,(V.laws.power_spec _ _).mpr l⟩⟩⟩

theorem march_step (m : V.Map w V.omega A)
    (h : Record V x n i b F)
    (r : March V P L J w x y) :
    ∃ j q B, Record V y (V.succ n) j q B ∧ MoveTo V P L J (V.app w n) i b F j q B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,e,rfl,d,g⟩ := r
  obtain ⟨rfl,rfl,rfl,rfl⟩ := record_uniq h c
  rw [map_at m d]
  exact ⟨_,_,_,e,g⟩

end IU13B2.Dyadic.InternalTree.Rise
