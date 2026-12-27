import IU4102ColumnSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}

def ColumnCell (w I z o k π x m f : V) : Prop :=
  ∃ l, val π m l ∧ TrialCell w I z o x k l f

def columnCellF (w I z o k π x m f : Nat) : F :=
  ex (both (valF (π+1) (m+1) 0) (trialCellF (w+1) (I+1) (z+1) (o+1) (x+1) (k+1) 0 (f+1)))

theorem columnCellS (s : Nat → V) (w I z o k π x m f : Nat) :
    sat (columnCellF w I z o k π x m f) s ↔
      ColumnCell (s w) (s I) (s z) (s o) (s k) (s π) (s x) (s m) (s f) := by
  simp only [columnCellF,ColumnCell,exS,andS,valS,trialCellS,push]

def ColumnRow (w I z o k π x S : V) : Prop :=
  fam S (el w) ∧ ∀ m f, val S m f ↔ m ∈ w ∧ ColumnCell w I z o k π x m f

def columnRowF (w I z o k π x S : Nat) : F :=
  both (rankFamF w S) (.all (.all (iffF (valF (S+2) 1 0) (both (.mem 1 (w+2))
    (columnCellF (w+2) (I+2) (z+2) (o+2) (k+2) (π+2) (x+2) 1 0)))))

theorem columnRowS (s : Nat → V) (w I z o k π x S : Nat) :
    sat (columnRowF w I z o k π x S) s ↔
      ColumnRow (s w) (s I) (s z) (s o) (s k) (s π) (s x) (s S) := by
  simp only [columnRowF,ColumnRow,rankFamS,andS,sat,iffS,valS,columnCellS,push]

def InstallRow (w I z o a D k π x Y : V) : Prop :=
  ∃ S, ColumnRow w I z o k π x S ∧ ChangeAt a D k S Y

def installRowF (w I z o a D k π x Y : Nat) : F :=
  ex (both (columnRowF (w+1) (I+1) (z+1) (o+1) (k+1) (π+1) (x+1) 0)
    (changeAtF (a+1) (D+1) (k+1) 0 (Y+1)))

theorem installRowS (s : Nat → V) (w I z o a D k π x Y : Nat) :
    sat (installRowF w I z o a D k π x Y) s ↔
      InstallRow (s w) (s I) (s z) (s o) (s a) (s D) (s k) (s π) (s x) (s Y) := by
  simp only [installRowF,InstallRow,exS,andS,columnRowS,changeAtS,push]

structure SplitChart (w I z o a D k π X p : V) : Prop where
  slots : maps π w w
  base : RawAddressData w a D
  chart : graph p (RealStream w) (el X)
  read : ∀ x Y, val p x Y ↔ maps x w w ∧ InstallRow w I z o a D k π x Y

theorem columnRow (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (gx : maps x w w) (k : V)
    (gp : maps π w w) :
    ∃ S, TypedRoster w k S ∧ ∀ T, ColumnRow w I z o k π x T ↔ T = S := by
  obtain ⟨S,gS,read⟩ := codedGraph (A := el w) (T := CellShape w k) H ⟨w,fun _ => Iff.rfl⟩
    (ColumnCell w I z o k π x) (columnCellF 2 3 4 5 6 7 8 1 0)
    (push w (push I (push z (push o (push k (push π (fun _ => x))))))) (by intros; simp only [columnCellS,push])
    (by
      intro m mw
      obtain ⟨l,ml⟩ := total gp mw
      obtain ⟨f,shape,eq⟩ := trialCell H hw num gx k (typed gp ml).2
      refine ⟨f,shape,fun g => ⟨?_,fun e' => ⟨l,ml,(eq g).mpr e'⟩⟩⟩
      rintro ⟨b,mb,gb⟩
      exact (eq g).mp ((unique gp mb ml) ▸ gb))
  have step : ColumnRow w I z o k π x S := ⟨retype gS fun _ _ _ => trivial,read⟩
  exact ⟨S,gS,fun T => ⟨fun h' => graphValUnique H h'.1 gS fun m f =>
    (h'.2 m f).trans (read m f).symm,fun e' => e'.symm ▸ step⟩⟩

theorem splitChart (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (space : ∀ D, D ∈ X ↔ RawAddressData w a D) (dx : D ∈ X) (k : V)
    (gp : maps π w w) : ∃ p, SplitChart w I z o a D k π X p := by
  have rd := (space D).mp dx
  obtain ⟨p,gp',read⟩ := codedGraph (A := RealStream w) (T := el X) H (graphSpace H w w)
    (InstallRow w I z o a D k π) (installRowF 2 3 4 5 6 7 8 9 1 0)
    (push w (push I (push z (push o (push a (push D (push k (fun _ => π)))))))) (by intros; simp only [installRowS,push])
    (by
      intro x gx
      obtain ⟨S,gS,eq⟩ := columnRow H hw num gx k gp
      obtain ⟨Y,ey⟩ := changeAtExists H rd.family k S
      refine ⟨Y,(space Y).mpr (changeAtTyped rd gS.fits ((ey Y).mpr rfl)),fun T =>
        ⟨?_,fun et => ⟨S,(eq S).mpr rfl,(ey T).mpr et⟩⟩⟩
      rintro ⟨R,cr,cy⟩
      exact (ey T).mp (((eq R).mp cr) ▸ cy))
  exact ⟨p,gp,rd,gp',read⟩

theorem SplitChart.atSlot (ch : SplitChart w I z o a D k π X p) (ka : k ∈ a)
    (xy : val p x Y) (ml : val π m l) : rel Y k m f ↔ TrialCell w I z o x k l f := by
  obtain ⟨_,S,⟨_,read⟩,change⟩ := (ch.read x Y).mp xy
  have ks : val Y k S := (change.2 k S).mpr ⟨ka,.inl ⟨rfl,rfl⟩⟩
  constructor
  · rintro ⟨T,kt,mf⟩
    obtain ⟨_,b,mb,cell⟩ := (read m f).mp ((unique change.1 kt ks) ▸ mf)
    exact (unique ch.slots mb ml) ▸ cell
  · intro h'
    exact ⟨S,ks,(read m f).mpr ⟨(typed ch.slots ml).1,l,ml,h'⟩⟩

theorem SplitChart.away (ch : SplitChart w I z o a D k π X p) (xy : val p x Y)
    (ik : i ≠ k) (f : V) : val D i f ↔ val Y i f := by
  obtain ⟨_,_,_,change⟩ := (ch.read x Y).mp xy
  exact change.elsewhere ch.base ik f

theorem SplitChart.before (H : ZF V) (ch : SplitChart w I z o a D k π X p)
    (xy : val p x Y) : RawBelow D Y k :=
  fun _ ik => ch.away xy (fun e' => noSelfMem H k (e' ▸ ik))


end IU4102.Native
