import J821Walk
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def StableWalk (s : Fn M) (k : N M) (G : M.obj) (a : Real M) (i : N M) :=
  ∃ n, ∀ b, Agree a b n → walk s k G b i = walk s k G a i
variable {s : Fn M} {k h : N M} {G R : M.obj} {a B : Real M}

theorem best_local (hs : Inside s) (t : Can s k G h a) :
    ∃ n, ∀ b, Agree a b n → bestMove s k G h b = bestMove s k G h a := by
  let c := bestMove s k G h a
  have m := best_spec hs t
  refine ⟨c,fun b e => ?_⟩
  have w : Machine.Smallest (Fits s k G h b) c := by
    refine ⟨fitsL _ _ _ _ _ _ _ e m.1,fun j l r => m.2 j l ?_⟩
    exact fitsL _ _ _ _ _ _ _ (fun i d => (e _ (trans d l)).symm) r
  exact pick_spec w (fun _ r => r.eq w)

theorem stable_walk (hs : Inside s) (p : Env M G (start M) a) (d : Pass s k G a)
    (i : N M) : StableWalk s k G a i := by
  apply D.ind (r:=StableWalk s k G a) _ _ _ i
  · apply D.exN; apply allR
    let t := (Num.norm (V.root M)).up.up
    let b := RV.view (V.last (base M).up)
    exact (agreeD (RV.const _) b (Num.norm (V.last (base M))).up).imp
      ((walkD hs _ _ b t).eq (walkD hs _ _ (RV.const _) t))
  · exact ⟨0,fun b _ => (iter_zero _ (advStep hs k G b)).trans
      (iter_zero _ (advStep hs k G a)).symm⟩
  · rintro j ⟨m,r⟩
    obtain ⟨n,g⟩ := best_local hs (d _ (walk_env hs p d j))
    refine ⟨plus m n,fun b e => ?_⟩
    rw [walk_s hs,walk_s hs]
    simp only [reply,r b (e.mono (leP _ _)),g b (e.mono (leQ _ _))]

theorem walk_code (hs : Inside s) (k : N M) (G : M.obj) :
    ∃ C : Real M, ∀ a, Env M G (start M) a → Pass s k G a →
      ∀ i, bit (sndReal (runI s (reply s k G a))) i = 1 ↔ OpenAt C i a := by
  let T := fun i w => ∀ x, InCyl x w → readBit s k G x i = 1
  let t := (Num.norm (V.root M)).up
  let x := RV.view (V.last (base M))
  obtain ⟨C,e⟩ := mark_set T (by
    apply allR
    exact (inCylD x t.hi).imp ((readBitD hs _ _ x t.lo).eq (Num.const _)))
  refine ⟨C,fun a p d i => ?_⟩
  rw [walk_output hs]
  constructor
  · intro u
    obtain ⟨n,g⟩ := stable_walk hs p d i
    refine ⟨_,(e _ _).mpr ?_,own a n⟩
    intro b r
    rw [readBit,g b (agreeCyl r)]
    exact u
  · rintro ⟨v,r,l⟩
    exact (e _ _).mp r a l

def Piece (R : M.obj) (W C : Real M) :=
  ∀ a, ¬OpenAt W 0 a → ∃ y, Rel R a y ∧ ∀ i, bit y i = 1 ↔ OpenAt C i a
def Works (R : M.obj) (W : Real M) := ∃ C, Piece R W C

theorem pieceD (r : V A f) (v : RV A x) (t : RV A y) :
    D A (fun a => Piece (f a) (x a) (y a)) := by
  unfold Piece; jl
  · exact v.up
  · exact t.up.up.up
theorem worksR (R : M.obj) : Region M (Works (M:=M) R) := by
  intro Γ A i v
  apply D.exR
  exact pieceD (V.const _) v.up (RV.view (V.last _))

/-- Positive closed input admits a positive closed subdomain with
one internal sequence of relatively open bit sets. -/
theorem positive_piece (ad : AD M) (total : Total M R) (b : Large B k) :
    ∃ W : Real M, Large W (S (exponent k 0)) ∧ Works R W ∧
      ∀ a, ¬OpenAt W 0 a → ¬OpenAt B 0 a := by
  obtain ⟨s,hs,w⟩ := first_wins ad total b
  obtain ⟨G,W,l,t⟩ := positive_core ad hs (finite_avoidance hs w)
  obtain ⟨C,e⟩ := walk_code hs k G
  have ok (a) (r : ¬OpenAt W 0 a) :
      ¬OpenAt B 0 a ∧ Rel R a (sndReal (runI s (reply s k G a))) := by
    obtain ⟨p,d⟩ := t a r
    have g := I_correct hs w (reply_in hs k G a) (walk_safe hs p d)
    rw [walk_input hs p d] at g
    exact ⟨g.1,g.2.1⟩
  exact ⟨W,l,⟨C,fun a r => ⟨_,(ok a r).2,e a (t a r).1 (t a r).2⟩⟩,
    fun a r => (ok a r).1⟩
end IU821FO
