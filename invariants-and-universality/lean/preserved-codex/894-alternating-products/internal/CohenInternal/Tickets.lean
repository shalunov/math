import CohenInternal.ClopenMarkov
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

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

def Rare (m b : N M) (D₀ : N M → Prop) := stretch (tally D₀ m) b ≤ m

theorem rareD {Q : Γ → N M → Prop} (m : Num C I) (b : Num C J)
    (d : D C.up (fun z => Q z.1 (asN M z.2))) :
    D C (fun t => Rare (I t) (J t) (Q t)) :=
  (stretchD (tallyD (P:=Q) d m) b).le m

theorem Rare.sub (q : Rare m b₀ D₀) (d : LocalPred M D₀) (e : LocalPred M D₁)
    (u : ∀ i, i < m → D₁ i → D₀ i) : Rare m b₀ D₁ :=
  ll (stretch_mono _ ((tally_card e m).subset (tally_card d m)
    fun i h => ⟨u i h.2 h.1,h.2⟩)) q

def Detected (p : Op M) (B R : Real M) (i n : N M) :=
  Detect p i (Cyl R n) (graph B)

theorem detectedD (p : Op M) (b : RV C x) (r : RV C y) (i : Num C I) (n : Num C J) :
    D C (fun t => Detected p (x t) (y t) (I t) (J t)) := by
  have v := (detect_test p ident.left ident.right).definition (i.cp (cylD r n)) (Listing.graphD b)
  simpa only [Detected,lo_cp,hi_cp] using v

theorem Detected.persists (h : Detected p B R i k) (l : k ≤ n) : Detected p B R i n :=
  detect_later h (own R k) (by rwa [Cyl,lo_tab])

theorem Detected.sound (h : Detected p B R i k) : Hits p (graph (join B R)) i := by
  obtain ⟨t,y⟩ := (detect_iff _ _ _ _).mp h
  exact (cert_spec _ _ _ _).mpr ⟨t,_,y,own _ _⟩

theorem finite_seen (p : Op M) (B R : Real M) (f : Inside a) (m : N M) :
    ∃ k, ∀ i, i < m → Hits p (graph (join B R)) (a i) → Detected p B R (a i) k := by
  let F := fun i => Detected p B R (a i)
  have d : SeqDef M F :=
    fun i j => detectedD p (RV.const _) (RV.const _) ((FnV.fixed f).call i) j
  have g : Inside (fun i => minim (F i)) :=
    graph_exists (minD (P:=fun z => F (asN M z))
      (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨k,y⟩ := finite_bound g m
  refine ⟨k,fun i l t => ?_⟩
  obtain ⟨v,w,b,h⟩ := (cert_spec _ _ _ _).mp t
  have u : ∃ j, F i j :=
    ⟨lo w,detect_later ((detect_iff _ _ _ _).mpr ⟨v,b⟩) h (refl _)⟩
  exact Detected.persists (min_spec (SeqDef.row d i) u).1 (y i l)

end CohenWords.Internal
