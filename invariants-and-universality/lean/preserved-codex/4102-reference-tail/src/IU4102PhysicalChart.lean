import IU4102RankColumns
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
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}


def ReadRank (w I z o N x i S : V) : Prop :=
  ∃ f, val N i f ∧ ColumnRow w I z o i f x S

def readRankF (w I z o N x i S : Nat) : F :=
  ex (both (valF (N+1) (i+1) 0)
    (columnRowF (w+1) (I+1) (z+1) (o+1) (i+1) 0 (x+1) (S+1)))

theorem readRankS (s : Nat → V) (w I z o N x i S : Nat) :
    sat (readRankF w I z o N x i S) s ↔
      ReadRank (s w) (s I) (s z) (s o) (s N) (s x) (s i) (s S) := by
  simp only [readRankF,ReadRank,exS,andS,valS,columnRowS,push]

def FullRead (w a I z o N x D : V) : Prop :=
  fam D (el a) ∧ ∀ i S, val D i S ↔ i ∈ a ∧ ReadRank w I z o N x i S

def fullReadF (w a I z o N x D : Nat) : F :=
  both (rankFamF a D) (.all (.all (iffF (valF (D+2) 1 0)
    (both (.mem 1 (a+2)) (readRankF (w+2) (I+2) (z+2) (o+2) (N+2) (x+2) 1 0)))))

theorem fullReadS (s : Nat → V) (w a I z o N x D : Nat) :
    sat (fullReadF w a I z o N x D) s ↔
      FullRead (s w) (s a) (s I) (s z) (s o) (s N) (s x) (s D) := by
  simp only [fullReadF,FullRead,andS,rankFamS,sat,iffS,valS,readRankS,push]

theorem ColumnBank.decode (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (gx : maps x w w) : ∃ D, RawAddressData w a D ∧ ∀ T, FullRead w a I z o N x T ↔ T = D := by
  have one (i : V) (ia : i ∈ a) :
      ∃ S, TypedRoster w i S ∧ ∀ T, ReadRank w I z o N x i T ↔ T = S := by
    obtain ⟨f,nf⟩ := total bank.family ia
    obtain ⟨S,gs,eq⟩ := columnRow H hw num gx i (bank.reads i f nf).1
    refine ⟨S,gs,fun T => ⟨?_,fun u => ⟨f,nf,(eq T).mpr u⟩⟩⟩
    rintro ⟨g,ng,col⟩
    exact (eq T).mp ((unique bank.family ng nf) ▸ col)
  obtain ⟨D,gD,read⟩ := codedGraph (A := el a) (T := fun _ => True) H ⟨a,fun _ => Iff.rfl⟩
    (ReadRank w I z o N x) (readRankF 2 3 4 5 6 7 1 0)
    (push w (push I (push z (push o (push N (fun _ => x)))))) (by intros; simp only [readRankS,push]) (by
      intro i ia
      obtain ⟨S,_,eq⟩ := one i ia
      exact ⟨S,trivial,eq⟩)
  have spec : FullRead w a I z o N x D := ⟨gD,read⟩
  have fit (i S : V) (ds : val D i S) : EntryFits w i S := by
    obtain ⟨ia,entry⟩ := (read i S).mp ds
    obtain ⟨T,gt,eq⟩ := one i ia
    exact ((eq S).mp entry).symm ▸ gt.fits
  exact ⟨D,⟨gD,fun i S v => (fit i S v).1,fun i j S v ji => (fit i S v).2.1 ⟨j,ji⟩,
    fun i S v => (fit i S v).2.2⟩,fun T => ⟨fun h' => graphValUnique H h'.1 gD fun i S =>
    (h'.2 i S).trans (read i S).symm,fun eq => eq.symm ▸ spec⟩⟩

structure PhysicalChart (w a I z o N X p : V) : Prop where
  fn : graph p (RealStream w) (el X)
  space : ∀ D, D ∈ X ↔ RawAddressData w a D
  read : ∀ x D, val p x D ↔ maps x w w ∧ FullRead w a I z o N x D

theorem physicalChart (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (space : ∀ D, D ∈ X ↔ RawAddressData w a D) :
    ∃ p, PhysicalChart w a I z o N X p := by
  obtain ⟨p,gp,read⟩ := codedGraph (A := RealStream w) (T := el X) H (graphSpace H w w)
    (FullRead w a I z o N) (fullReadF 2 3 4 5 6 7 1 0)
    (push w (push a (push I (push z (push o (fun _ => N)))))) (by intros; simp only [fullReadS,push]) (by
      intro x gx
      obtain ⟨D,raw,eq⟩ := bank.decode H hw num gx
      exact ⟨D,(space D).mpr raw,eq⟩)
  exact ⟨p,gp,space,read⟩

theorem PhysicalChart.cell (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (mb : rel N i m b) :
    rel D i m v ↔ TrialCell w I z o x i b v := by
  obtain ⟨ia,mw,_⟩ := bank.typeOf mb
  have rd := (chart.space D).mp (typed chart.fn xd).2
  obtain ⟨S,ds⟩ := total rd.family ia
  obtain ⟨_,f,nf,_,cs⟩ := (((chart.read x D).mp xd).2.2 i S).mp ds
  obtain ⟨g,ng,gb⟩ := mb
  have fb : val f m b := (unique bank.family ng nf) ▸ gb
  refine (rd.readCell ds).trans ((cs m v).trans ⟨?_,fun h' => ⟨mw,b,fb,h'⟩⟩)
  rintro ⟨_,l,fl,lv⟩
  exact (unique (bank.reads i f nf).1 fl fb) ▸ lv


end IU4102.Native
