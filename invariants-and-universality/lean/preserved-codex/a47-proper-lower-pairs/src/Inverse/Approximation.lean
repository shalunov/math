import Inverse.Compile
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : N M → Real M} {h : Fn M}

def closedRow (D₀ : N M → Real M) (i n : N M) (Z : Real M) :=
  ∀ j, j < n → ∃ m, ¬ OpenAt (D₀ (cp i (cp j m))) 0 Z

def piRow (D₀ : N M → Real M) (i : N M) (Z : Real M) :=
  ∀ j, ∃ m, ¬ OpenAt (D₀ (cp i (cp j m))) 0 Z

theorem openTableD (u : Computes (bit X) h) (d : Table D₀ h) :
    ChoiceDef M (fun i => OpenAt (D₀ i) 0) := by
  intro Γ A i y a b
  apply D.congr (p:=fun z => ∃ n, stage (D₀ (i z)) 0 n (y z))
  · exact D.exN (tableStageD u d a.up (Num.norm (V.last _)) b.up)
  exact fun _ => (covered _ _ _).symm

theorem closedRowD (u : Computes (bit X) h) (d : Table D₀ h) (i : N M) :
    ChoiceDef M (closedRow D₀ i) := by
  intro Γ A n y a b
  apply D.allN
  let j := Num.norm (V.last A)
  apply (j.lt a.up).imp
  apply D.exN
  exact (openTableD u d ((Num.const i).cp (j.up.cp (Num.norm (V.last _)))) b.up.up).neg

theorem piRowD (u : Computes (bit X) h) (d : Table D₀ h) : ChoiceDef M (piRow D₀) := by
  intro Γ A i y a b
  apply D.allN
  apply D.exN
  exact (openTableD u d (a.up.up.cp ((Num.norm (V.last A)).up.cp
    (Num.norm (V.last _)))) b.up.up).neg

/-- If a countable intersection is null, a sufficiently long
initial intersection is as small as desired. -/
theorem finiteCheap (ad : AD M) (u : Computes (bit X) h) (d : Table D₀ h)
    (w : ∀ l, Thin (piRow D₀ i) l) (k : N M) : ∃ n, Thin (closedRow D₀ i n) k := by
  let F := fun n z => ¬ closedRow D₀ i n z ∨ piRow D₀ i z
  have v : ChoiceDef M F := fun n y =>
    (closedRowD u d i n y).neg.or (piRowD u d (Num.const i) y)
  have b : nested F :=
    fun l _ a => a.elim (fun t => .inl (fun p => t (fun j e => p j (tll e l)))) Or.inr
  have c (x) : ∃ n, F n x := by
    by_cases t : piRow D₀ i x
    · exact ⟨0,.inr t⟩
    obtain ⟨j,m⟩ := Classical.not_forall.mp t
    exact ⟨S j,.inl fun a => m (a j (next _))⟩
  obtain ⟨n,p⟩ := eventual_all ad v b c (S k)
  refine ⟨n,(p.either (w (S k))).sub ?_⟩
  intro x a
  by_cases t : piRow D₀ i x
  · exact .inr t
  exact .inl (fun y => (y.resolve_right t) a)

theorem selectPrecision (u : Computes (bit X) h) (d : Table D₀ h) :
    ∃ a, Computes (bit (jump X)) a ∧ ∀ i k, ∃ v,
      Reaches (D₀ i) 0 k v (a (cp i k)) ∧ Cap (D₀ i) k (S v) := by
  obtain ⟨l,g,t⟩ := selectDigits u d
  let H := fun i m => Reaches (D₀ (lo i)) 0 (hi i) (l (cp (lo i) (hi i))) m
  have s : Check (bit (jump X)) (fun z => H (lo z) (hi z)) := by
    have w := (Computes.trans (le_jump X) u).ap (ident.left.left.pair ident.right)
    apply (Check.le (shiftPC (g.ap (ident.left.left.pair ident.left.right)) ident.right)
      (shiftPC w.right ident.left.right)).congr
    intro z
    rw [(d _ _).2]
    rfl
  obtain ⟨a,va,ha⟩ := choose_check (P:=H) s (fun i => (t _ _).1)
  refine ⟨a,va,fun i k => ?_⟩
  have q := ha (cp i k)
  simp only [H,lo_cp,hi_cp] at q
  exact ⟨_,q,(t _ _).2⟩

def accurate (D₀ : N M → Real M) (a : Fn M) :=
  ∀ i k, ∃ v, Reaches (D₀ i) 0 k v (a (cp i k)) ∧ Cap (D₀ i) k (S v)

theorem excess (v : accurate D₀ a) (i k : N M) :
    Thin (fun x => OpenAt (D₀ i) 0 x ∧ ¬stage (D₀ i) 0 (a (cp i k)) x) k := by
  let U := D₀ i
  let m := a (cp i k)
  let F := Tail U 0 m
  obtain ⟨j,p,r⟩ := v i k
  have c : ChoiceDef M F := fun n x =>
    (stageD (RV.const U) (Num.const 0) n x).and
      (stageD (RV.const U) (Num.const 0) (Num.const m) x).neg
  have s : nested F := fun l x t => ⟨stage_mono l x t.1,t.2⟩
  have t (n) : Thin (F n) k :=
    Reading.clopen_thin (tailR _ _ _ _) (cutTail p r n).1 (cutTail p r n).2
  apply (union_price c s (fun n x h => ⟨n,fun y e => (cutTail p r n).1 x y e h⟩) t).sub
  rintro x ⟨u,w⟩
  obtain ⟨n,b⟩ := (covered _ _ _).mp u
  exact ⟨n,b,w⟩

end Inverse
