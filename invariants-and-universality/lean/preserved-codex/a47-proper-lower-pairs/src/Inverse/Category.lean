import Inverse.Counterplay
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

def afterFirst (f : Fn M) (X : Real M) (n : N M) :=
  IU823FO.put (hi (positionAt f X n)) (offerAt f X n)

theorem afterFirstD (u : Inside f) (v : RV A x) (a : Num A p) :
    Num A (fun z => afterFirst f (x z) (p z)) :=
  let w := positionD u v a
  w.hi.put ((FnV.fixed u).call (a.cp w.lo))

theorem afterFirstNext (u : Inside f) (X : Real M) (n : N M) :
    afterFirst f X (S n) = IU821FO.trial (onI f) (firstKey f n (positionAt f X n))
      (firstFit (onI f) X (firstKey f n (positionAt f X n))) := by
  unfold afterFirst offerAt
  have h : positionAt f X (S n) = respond f X n (positionAt f X n) :=
    iter_succ _ (respondStep u _) _
  simp only [h,respond,firstAt,replyAt,firstKey,IU821FO.trial,onI,lo_cp,hi_cp]

theorem readFirst (u : Inside f) (g : InCyl X (IU823FO.put 0 (f (cp 0 0))))
    (h : ∀ j, IU821FO.guard (onI f) j X) :
    IU823FO.input (offerAt f X) (acceptAt f X) = X := by
  have r (n : N M) : InCyl X (afterFirst f X n) := by
    apply D.ind (r:=fun k => InCyl X (afterFirst f X k)) _ _ _ n
    · exact inCylD (RV.const _) (afterFirstD u (RV.const _) (Num.norm (V.root _)))
    · simp only [afterFirst,offerAt,firstAt,positionAt,iter_zero _ (respondStep u _),
        lo_cp,hi_cp,g]
    intro k b
    rw [afterFirstNext u]
    apply (fit_min (onI_in u) (h _) ?_).1
    rw [firstKey,hi_cp]
    exact b
  apply Real.by_bit
  intro i
  have p := offer_in u X
  have q := accept_in u X
  have l := tll (next i) ((words p q).size (S i))
  rw [read_bit p q l,positionWord u]
  rw [positionWord u] at l
  exact ((r (S i)).down (prePut _ _) i l).symm

def fullCat (F : Real M → Prop) := ∃ D₀, Dense D₀ ∧ ∀ X, AllOpen D₀ X → F X

/-- A model-definable set either contains a dense intersection or
its complement contains such an intersection on a cylinder. -/
theorem category_alternative (ad : AD M) {F : Real M → Prop} (d : Region M F) :
    fullCat F ∨ ∃ w D₀, Dense D₀ ∧ ∀ X, InCyl X w → AllOpen D₀ X → ¬F X := by
  have a : PayDef M (fun p q => ¬ F (IU823FO.input p q)) :=
    fun u v => (d ((FnV.rd u).stream (FnV.rd v)).tape).neg
  rcases determine (P:=fun p q => ¬ F (IU823FO.input p q)) ad a with ⟨s,u,r⟩|⟨s,u,r⟩
  · obtain ⟨D₀,b,c⟩ := (both_banks u).1
    refine .inr ⟨IU823FO.put 0 (s (cp 0 0)),D₀,b,fun x g h => ?_⟩
    have t : PlaysI s (offerAt s x) (acceptAt s x) := by
      intro n
      rw [positionHist u];rfl
    have z := r _ _ (offer_in u x) (accept_in u x) t
    rwa [readFirst u g (c _ h)] at z
  obtain ⟨D₀,b,c⟩ := (both_banks u).2
  refine .inl ⟨D₀,b,fun x g => ?_⟩
  have z := not_not.mp (r _ _ (left_in u x) (right_in u x) (follows_II u x))
  rwa [reads_input u (c _ g)] at z

end Inverse
