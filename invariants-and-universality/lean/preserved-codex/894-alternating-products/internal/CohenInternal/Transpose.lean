import CohenInternal.MixedPath
import RR.ModelPile
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

theorem matrix_flip (f : SeqDef M F₀) (n m : N M) :
    area n m F₀ ≤ area m n (fun j i => F₀ i j) := by
  apply (area_card f n m).le (area_card (R:=fun j i => F₀ i j) (fun a b => f b a) m n)
    (f:=fun x => cp (hi x) (lo x))
    (graph_exists ((Num.norm (V.root M)).hi.cp (Num.norm (V.root M)).lo))
  · rintro _ ⟨i,j,y,⟨g,h⟩,rfl⟩
    exact ⟨j,i,h,⟨g,y⟩,by rw [lo_cp,hi_cp]⟩
  rintro _ _ ⟨i,j,_,_,rfl⟩ ⟨i',j',_,_,rfl⟩ e
  simp only [lo_cp,hi_cp] at e
  obtain ⟨rfl,rfl⟩ := cp_inj e
  rfl

theorem stretched_sum (u : Inside a) (n t : N M) :
    sigma n (fun i => stretch (a i) t) = stretch (sigma n a) t := by
  have g : Inside (fun i => stretch (a i) t) :=
    graph_exists (stretchD ((FnV.fixed u).call (Num.norm (V.root M))) (Num.const _))
  apply D.ind (r:=fun m => sigma m (fun i => stretch (a i) t) =
    stretch (sigma m a) t) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (sigmaD i (FnV.fixed g)).eq (stretchD (sigmaD i (FnV.fixed u)) (Num.const _))
  · rw [sigma0 g,sigma0 u,zero_stretch]
  intro i e
  rw [sigmaS g,sigmaS u,e,stretch_add]

theorem tally_rows (f : SeqDef M F₀) (m : N M) : Inside (fun i => tally (F₀ i) m) :=
  graph_exists (tallyD (P:=fun z => F₀ (asN M z))
    (f (Num.norm (V.root M)).up (Num.norm (V.last _))) (Num.const _))

theorem stretched_in (u : Inside a) (t : N M) : Inside (fun i => stretch (a i) t) :=
  graph_exists (stretchD ((FnV.fixed u).call (Num.norm (V.root M))) (Num.const _))

/-- Each failed ticket misses at least a 2^-t share of the child
cylinders, while each child misses at most a 2^-(t+b) share of tickets. -/
theorem matrix_markov (f : SeqDef M F₀)
    (low : ∀ i, i < n → pow h ≤ stretch (tally (F₀ i) (pow h)) t)
    (high : ∀ j, j < pow h → stretch (tally (fun i => F₀ i j) n) (plus t b₀) ≤ m) :
    stretch n b₀ ≤ m := by
  have l : times n (pow h) ≤ stretch (area n (pow h) F₀) t := by
    rw [area,← stretched_sum (tally_rows f _)]
    exact sigma_mono (inside_const _) (stretched_in (tally_rows f _) _) low
  have g : SeqDef M (fun j i => F₀ i j) := fun j i => f i j
  have u : stretch (area (pow h) n (fun j i => F₀ i j)) (plus t b₀) ≤ times (pow h) m := by
    rw [area,← stretched_sum (tally_rows g _)]
    exact sigma_mono (stretched_in (tally_rows g _) _) (inside_const _) high
  have r := ll (stretch_mono b₀ l) (by
    rw [←stretch_assoc]
    exact ll (stretch_mono _ (matrix_flip f n (pow h))) u)
  rw [power_right,power_left,stretch_swap] at r
  exact cancel_stretch r

end CohenWords.Internal
