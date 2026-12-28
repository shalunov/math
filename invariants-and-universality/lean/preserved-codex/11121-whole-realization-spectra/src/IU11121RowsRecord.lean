import IU11121RowsDependentRecursion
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

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}

def stageRecord (V : ZFCModel.{0}) (H B c e a b : V.obj) :=
  V.ordered (V.ordered H B) (V.ordered (V.ordered c e) (V.ordered a b))

theorem record_inj (eq : stageRecord V h₀ B₀ c₀ e₀ a₀ b₀ = stageRecord V h₁ B₁ c₁ e₁ a₁ b₁) :
    h₀ = h₁ ∧ B₀ = B₁ ∧ c₀ = c₁ ∧ e₀ = e₁ ∧ a₀ = a₁ ∧ b₀ = b₁ := by
  obtain ⟨x,y⟩ := ordered_inj (M:=V) eq
  obtain ⟨u,v⟩ := ordered_inj (M:=V) x
  obtain ⟨w,z⟩ := ordered_inj (M:=V) y
  obtain ⟨r,s⟩ := ordered_inj (M:=V) w
  exact ⟨u,v,r,s,ordered_inj (M:=V) z⟩

theorem recordTerm (V : ZFCModel.{0}) (h B c e a b : ℕ) :
    Term V (fun z => stageRecord V (z h) (z B) (z c) (z e) (z a) (z b)) :=
  tOrdered (tOrdered (tIndex V h) (tIndex V B))
    (tOrdered (tOrdered (tIndex V c) (tIndex V e)) (tOrdered (tIndex V a) (tIndex V b)))

theorem recordD (V : ZFCModel.{0}) (x h B c e a b : ℕ) :
    V.D (fun z => z x = stageRecord V (z h) (z B) (z c) (z e) (z a) (z b)) :=
  (recordTerm V h B c e a b) 0 x

theorem recordPairD (V : ZFCModel.{0}) (f i h B c e a b : ℕ) :
    V.D (fun z => V.atPair (z f) (z i) (stageRecord V (z h) (z B) (z c) (z e) (z a) (z b))) :=
  liftatPair (tIndex V f) (tIndex V i) (recordTerm V h B c e a b)

def RecordColumns (V : ZFCModel.{0}) (J f C E A R : V.obj) :=
  ∀ i, V.mem i J → ∀ H B c e a b, V.atPair f i (stageRecord V H B c e a b) →
    (∀ t, V.atPair C i t ↔ t = c) ∧ (∀ t, V.atPair E i t ↔ t = e) ∧
    (∀ t, V.atPair A i t ↔ t = a) ∧ (∀ t, V.atPair R i t ↔ t = b)

theorem columnsD (V : ZFCModel.{0}) (J f C E A R : ℕ) :
    V.D (fun z => RecordColumns V (z J) (z f) (z C) (z E) (z A) (z R)) := by
  unfold RecordColumns
  repeat' first | apply recordPairD | apply D.atPair | apply D.equal | apply D.atom |
    apply D.every | apply D.imp | apply D.iff | apply D.both

def recordField {α : Type} (k : Fin 4) (c e a b : α) :=
  if k = 0 then c else if k = 1 then e else if k = 2 then a else b

def ReadField (V : ZFCModel.{0}) (k : Fin 4) : GroundRelation V :=
  fun z i v => ∃ H B c e a b, V.atPair (z 0) i (stageRecord V H B c e a b) ∧
    v = recordField k c e a b

theorem readFieldD (V : ZFCModel.{0}) (k : Fin 4) :
    InternallyCodedRelation V (ReadField V k) := by
  intro ι i y
  unfold ReadField
  iterate 6 apply D.some
  apply D.both (recordPairD V (ι 0+6) (i+6) 5 4 3 2 1 0)
  fin_cases k <;> apply D.equal

def HasRecords (V : ZFCModel.{0}) (J f : V.obj) :=
  ∀ i, V.mem i J → ∃ H B c e a b, V.atPair f i (stageRecord V H B c e a b)

theorem record_column (mf : V.Map f J X) (ok : HasRecords V J f) (k : Fin 4) :
    ∃ F, ∀ i, V.mem i J → ∀ H B c e a b, V.atPair f i (stageRecord V H B c e a b) →
      ∀ t, V.atPair F i t ↔ t = recordField k c e a b := by
  obtain ⟨Y,F,mF,read⟩ := witness_function (A:=J) (readFieldD V k) (V.env f) (by
    intro i mi
    obtain ⟨H,B,c,e,a,b,m⟩ := ok i mi
    exact ⟨_,H,B,c,e,a,b,m,rfl⟩)
  refine ⟨F,?_⟩
  intro i mi H B c e a b at' t
  obtain ⟨H',B',c',e',a',b',mt,v⟩ := read i mi
  change V.atPair f i (stageRecord V H' B' c' e' a' b') at mt
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj ((map_at mf at').symm.trans (map_at mf mt))
  exact ⟨fun h => (map_at mF h).symm.trans v,
    fun h => (show V.app F i = t from v.trans h.symm) ▸ (mF.2 _ mi).2⟩

theorem record_columns (mf : V.Map f J X) (ok : HasRecords V J f) :
    ∃ C E A R, RecordColumns V J f C E A R := by
  obtain ⟨C,c⟩ := record_column mf ok 0
  obtain ⟨E,e⟩ := record_column mf ok 1
  obtain ⟨A,a⟩ := record_column mf ok 2
  obtain ⟨R,b⟩ := record_column mf ok 3
  exact ⟨C,E,A,R,fun i mi H B x y u v m =>
    ⟨c i mi H B x y u v m,e i mi H B x y u v m,
      a i mi H B x y u v m,b i mi H B x y u v m⟩⟩

end
end IU11121.Spectra.FreshRows
