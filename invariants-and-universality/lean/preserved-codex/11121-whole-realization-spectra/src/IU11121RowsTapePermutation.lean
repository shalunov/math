import IU11121RowsTapeChannel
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

def SpareMap (V : ZFCModel.{0}) (h : V.obj) :=
  V.Map h V.omega V.omega ∧ V.InjOn h V.omega ∧
    ∃ t, V.Map t V.omega V.omega ∧ V.InjOn t V.omega ∧
      ∀ n m, V.mem n V.omega → V.mem m V.omega → V.app h n ≠ V.app t m

theorem spare_permutation (sp : SpareMap V h) (sq : ProdSet V.toSets V.two V.omega K) :
    ∃ g, V.Map g K V.omega ∧ V.InjOn g K ∧ V.Onto g K V.omega ∧
      ∀ n, V.mem n V.omega → V.app g (V.ordered V.empty n) = V.app h n := by
  obtain ⟨mh,ih,t,mt,it,d⟩ := sp
  obtain ⟨S,m⟩ := V.cut V.omega (push V.omega (V.env h))
    (fun e => ∀ n, V.mem n (e 1) → ¬V.atPair (e 2) n (e 0)) (by sets16410)
  have s (x) : V.mem x S ↔ V.mem x V.omega ∧ ∀ n, V.mem n V.omega → ¬V.atPair h n x := m _
  have sub : V.sub S V.omega := fun _ m => ((s _).mp m).1
  have small : V.AtMost V.omega S := by
    refine ⟨t,⟨mt.1,fun n mn => ⟨(s _).mpr ⟨(mt.2 _ mn).1,?_⟩,(mt.2 _ mn).2⟩⟩,it⟩
    exact fun j k a => d _ _ k mn (map_at mh a)
  obtain ⟨f,mf,fi,fo⟩ := antisymm small (sub_bound sub)
  obtain ⟨R,rr⟩ := V.relate K V.omega
    (push V.empty (push V.one (push V.omega (push h (V.env f)))))
    (fun e => ∃ n, V.mem n (e 4) ∧ ((e 0 = V.ordered (e 2) n ∧ V.atPair (e 5) n (e 1)) ∨
      (e 0 = V.ordered (e 3) n ∧ V.atPair (e 6) n (e 1)))) (by sets16410)
  have me := (two_iff V.laws _).mpr (.inl (rfl : V.empty = V.empty))
  have mo := (two_iff V.laws _).mpr (.inr (rfl : V.one = V.one))
  obtain ⟨g,mg,ev⟩ := select rr (by
    intro x mx
    obtain ⟨i,n,mi,mn,rfl⟩ := (sq _).mp mx
    rcases (two_iff V.laws _).mp mi with rfl|rfl
    · exact ⟨_,(mh.2 _ mn).1,n,mn,.inl ⟨rfl,(mh.2 _ mn).2⟩⟩
    exact ⟨_,sub _ (mf.2 _ mn).1,n,mn,.inr ⟨rfl,(mf.2 _ mn).2⟩⟩)
  have side (x) (mx : V.mem x K) :
      ∃ n, V.mem n V.omega ∧ ((x = V.ordered V.empty n ∧ V.app g x = V.app h n) ∨
        (x = V.ordered V.one n ∧ V.app g x = V.app f n)) := by
    obtain ⟨n,mn,⟨e,p⟩|⟨e,p⟩⟩ := ev x mx
    · exact ⟨n,mn,.inl ⟨e,(map_at mh p).symm⟩⟩
    exact ⟨n,mn,.inr ⟨e,(map_at mf p).symm⟩⟩
  have diff (n m) (mn : V.mem n V.omega) (mm : V.mem m V.omega) : V.app h n ≠ V.app f m :=
    fun e => ((s _).mp (mf.2 _ mm).1).2 _ mn (e ▸ (mh.2 _ mn).2)
  have a (n) (mn : V.mem n V.omega) : V.app g (V.ordered V.empty n) = V.app h n := by
    obtain ⟨k,_,⟨eq,v⟩|⟨eq,_⟩⟩ := side _ ((prod_mem sq).mpr ⟨me,mn⟩)
    · rw [(ordered_inj (M:=V) eq).2] at v ⊢;exact v
    exact ((one_ne V.laws) (ordered_inj (M:=V) eq).1.symm).elim
  refine ⟨g,mg,?_,?_,a⟩
  · intro x y mx my eq
    obtain ⟨n,mn,⟨e,v⟩|⟨e,v⟩⟩ := side x mx <;>
      obtain ⟨l,ml,⟨b,w⟩|⟨b,w⟩⟩ := side y my <;> rw [v,w] at eq
    · rw [e,b,ih _ _ mn ml eq]
    · exact (diff _ _ mn ml eq).elim
    · exact (diff _ _ ml mn eq.symm).elim
    rw [e,b,fi _ _ mn ml eq]
  intro z mz
  by_cases ok : ∃ n, V.mem n V.omega ∧ V.atPair h n z
  · obtain ⟨n,mn,t⟩ := ok
    exact ⟨_,(prod_mem sq).mpr ⟨me,mn⟩,(a _ mn).trans (map_at mh t)⟩
  obtain ⟨n,mn,rfl⟩ := fo _ ((s _).mpr ⟨mz,fun _ m e => ok ⟨_,m,e⟩⟩)
  have y := (prod_mem sq).mpr ⟨mo,mn⟩
  refine ⟨_,y,?_⟩
  obtain ⟨k,_,⟨eq,_⟩|⟨eq,v⟩⟩ := side _ y
  · exact ((one_ne V.laws) (ordered_inj (M:=V) eq).1).elim
  rw [(ordered_inj (M:=V) eq).2] at v ⊢;exact v

end
end IU11121.Spectra.FreshRows
