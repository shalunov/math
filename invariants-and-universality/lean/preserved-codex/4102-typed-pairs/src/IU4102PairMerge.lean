import IU4102PairPayloads
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

def MergeValue (c f g m x : V) : Prop :=
  (∃ r, val c r m ∧ val f r x) ∨ ((¬ ∃ r, val c r m) ∧ val g m x)

def mergeValueF (c f g m x : Nat) : F :=
  alt (ex (both (valF (c+1) 0 (m+1)) (valF (f+1) 0 (x+1))))
    (both (.imp (ex (valF (c+1) 0 (m+1))) .bot) (valF g m x))

theorem mergeValueS (s : Nat → V) (c f g m x : Nat) :
    sat (mergeValueF c f g m x) s ↔
      MergeValue (s c) (s f) (s g) (s m) (s x) := by
  simp only [mergeValueF,MergeValue,orS,exS,andS,valS,sat,Not,push]


structure MergedRow (w k c f g S : V) : Prop where
  entries : TypedRoster w k S
  read : ∀ m x, val S m x ↔ m ∈ w ∧ MergeValue c f g m x

theorem SharedLabels.merge (H : ZF V) (left : SharedLabels w a L W k c priv₀)
    (gf : TypedRoster w k f) (gg : TypedRoster w k g) :
    ∃ S, MergedRow w k c f g S := by
  obtain ⟨S,gs,read⟩ := codedGraph (A := el w) (T := CellShape w k) H ⟨w,fun _ => Iff.rfl⟩
    (MergeValue c f g) (mergeValueF 2 3 4 1 0) (push c (push f fun _ => g))
    (by intros; simp only [mergeValueS,push])
    (by
      intro m mw
      by_cases h' : ∃ r, val c r m
      · obtain ⟨r,rm⟩ := h'
        obtain ⟨x,rx⟩ := total gf (typed left.labels rm).1
        refine ⟨x,(typed gf rx).2,fun y => ⟨?_,fun e => .inl ⟨r,rm,e.symm ▸ rx⟩⟩⟩
        rintro (⟨s,sm,sy⟩|⟨no,_⟩)
        · exact unique gf ((left.single s r m sm rm) ▸ sy) rx
        · exact (no ⟨r,rm⟩).elim
      obtain ⟨x,mx⟩ := total gg mw
      refine ⟨x,(typed gg mx).2,fun y => ⟨?_,fun e => .inr ⟨h',e.symm ▸ mx⟩⟩⟩
      rintro (⟨s,sm,_⟩|⟨_,my⟩)
      · exact (h' ⟨s,sm⟩).elim
      · exact unique gg my mx)
  exact ⟨S,gs,read⟩

theorem MergedRow.commonRead (left : SharedLabels w a L W k c priv₀)
    (roster : MergedRow w k c f g S) (rm : val c r m) : val S m x ↔ val f r x := by
  refine ⟨?_,fun rx => (roster.read m x).mpr ⟨(typed left.labels rm).2,.inl ⟨r,rm,rx⟩⟩⟩
  intro mx
  rcases ((roster.read m x).mp mx).2 with ⟨b,bm,bx⟩|⟨no,_⟩
  · exact (left.single b r m bm rm) ▸ bx
  · exact (no ⟨r,rm⟩).elim

theorem MergedRow.coincidence
    (left : SharedLabels w a L W k c₀ priv₀) (right : SharedLabels w a L W k c₁ priv₁)
    (s : MergedRow w k c₀ f g S) (t : MergedRow w k c₁ f h T)
    (fi : inj f) (fg : ApartRows f g) (fh : ApartRows f h) (gh : ApartRows g h)
    (mx : val S m x) (ny : val T n y) : x = y ↔ SharedIndex c₀ c₁ m n := by
  constructor
  · rintro rfl
    rcases ((s.read m x).mp mx).2 with ⟨b,bm,bx⟩|⟨_,gx⟩ <;>
      rcases ((t.read n x).mp ny).2 with ⟨r,rn,rx⟩|⟨_,hx⟩
    · exact ⟨b,bm,(fi r b x rx bx) ▸ rn⟩
    · exact (fh b n x bx hx).elim
    · exact (fg r m x rx gx).elim
    · exact (gh m n x gx hx).elim
  · rintro ⟨b,bm,bn⟩
    exact unique t.entries ((t.commonRead right bn).mpr ((s.commonRead left bm).mp mx)) ny

theorem MergedRow.distinct
    (left : SharedLabels w a L W k c priv₀) (s : MergedRow w k c f g S)
    (fi : inj f) (gi : inj g) (fg : ApartRows f g) : inj S := by
  intro m n x mx nx
  rcases ((s.read m x).mp mx).2 with ⟨b,bm,bx⟩|⟨_,gx⟩ <;>
    rcases ((s.read n x).mp nx).2 with ⟨r,rn,rx⟩|⟨_,hx⟩
  · exact unique left.labels bm ((fi r b x rx bx) ▸ rn)
  · exact (fg b n x bx hx).elim
  · exact (fg r m x rx gx).elim
  · exact gi m n x gx hx


end IU4102.Native
