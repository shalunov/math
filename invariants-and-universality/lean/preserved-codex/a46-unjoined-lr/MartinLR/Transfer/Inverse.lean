import MartinLR.Transfer.Projection

/-! The effective inverse step for both graph constructions.
Only the finite clopen form of the squared measure inequality is needed.
Every test here is a native oracle program in the indicated model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


namespace Inverse
open RR.Internal.Joint RR.Internal.Rounding
variable {X T r z y : Real M} {k j n c : N M} {p a b : Fn M}

/-- If every input leading into B lies in A, the cost is
μ(B)² ≤ 2^c μ(A), with no choice of an inverse on exceptional fibers. -/
def Cost (F : Real M → Real M → Prop) (c : N M) :=
  ∀ (n : N M) (A B : Real M → Prop), Region M A → Local n A → Region M B → Local n B →
    (∀ z y, F z y → B y → A z) →
      square (size B n) ≤ stretch (stretch (size A n) n) c

def index (c j : N M) := plus (S (ev j)) c

theorem bound {a b : N M} (h : square b ≤ stretch (stretch a n) c)
    (l : stretch a (S (index c j)) ≤ pow n) : stretch b (S j) ≤ pow n := by
  have eq : plus c (ev (S j)) = S (index c j) := by
    rw [ev,sp,ps,index,ev,sp,comm c,ps,sp]
  have u : square (stretch b (S j)) ≤ square (pow n) := by
    rw [square_scale,show square (pow n) = stretch (pow n) n from times_pow _ _]
    apply ll (stretch_mono _ h)
    rw [← stretch_assoc,stretch_swap,eq]
    exact stretch_mono _ l
  apply (total _ _).resolve_right
  intro f
  have v := RR.Internal.Energy.strict_times f (pow_pos n)
  have w := RR.Internal.Energy.strict_times f (IU823FO.trans (pow_pos n) f)
  rw [RR.Internal.Rounding.times_comm (pow n)] at w
  exact nlt u (IU823FO.trans v w)

theorem testPC (X : Real M) (u : Computes (bit X) p) (v : Computes (bit X) a)
    (l : Computes (bit X) b) :
    Check (bit X) (fun i => stage (test X) (a i) (b i) (sample (p i))) := by
  apply Check.congr _ fun _ => (replay _ _ _ _).symm
  apply checkSome _ l.succ
  apply (Check.eq (Computes.ap (test_computable X)
    ((v.ap ident.left).pair (prefix_check (u.ap ident.left) ident.right))) (kon 1)).congr
  intro i
  rw [bit_one]
  exact mark _ _ _

def Forced (X T : Real M) (c j n : N M) (y : Real M) :=
  ∀ z, Lives T n (join z y) → stage (test X) (index c j) n z

theorem forcedD (X T : Real M) (c j n : N M) : Region M (Forced X T c j n) := by
  intro Γ A Y y
  apply allR
  let z := RV.view (V.last A)
  exact ((stageD (RV.const _) (Num.const _) (Num.const _) (z.join y.up)).neg).imp
    (stageD (RV.const _) (Num.const _) (Num.const _) z)

theorem forcedL (X T : Real M) (c j n : N M) : Local n (Forced X T c j n) :=
  fun _ _ e h z v => h z (livesL _ _ _ _
    (fun i l => ((inter_agree (x:=z) (y:=z) (fun _ _ => rfl) e).mono (leP _ _) i l).symm) v)

theorem livesPC' {Y : N M → Real M} (u : TLe T X) (f : Accessible (bit X) Y)
    (v : Computes (bit X) a) :
    Check (bit X) (fun i => Lives T (a i) (Y i)) := by
  apply (livesPC u v (f.cylinder v)).congr
  intro i
  have l := agreeCyl (sample_mem (Cyl (Y i) (a i)))
  exact ⟨livesL _ _ _ _ (fun j h => (l j h).symm),livesL _ _ _ _ l⟩

theorem program (u : TLe T X) (c : N M) : Stages X (Forced X T c) := by
  refine ⟨forcedL _ _ _,fun j s n l y h z a =>
    stage_mono l z (h z fun v => a (stage_mono l _ v)),?_⟩
  let P := fun w k => Lives T (lo (hi w)) (join (sample k) (sample (hi (hi w)))) →
    stage (test X) (index c (lo w)) (lo (hi w)) (sample k)
  have g : Check (bit X) (fun i => P (lo i) (hi i)) := by
    have j : Computes (bit X) (fun i => index c (lo (lo i))) :=
      (ident.left.left.add ident.left.left).succ.add (kon c)
    have b := livesPC' u ((sampleAccess ident.right).weave
      (sampleAccess ident.left.right.right)) ident.left.right.left
    have v := testPC X ident.right j ident.left.right.left
    exact (b.both v.neg).neg.congr fun _ => ⟨fun p a => not_not.mp (fun e => p ⟨a,e⟩),
      fun p a => a.2 (p a.1)⟩
  apply (checkEvery (T:=P) g (lastWordPC ident.right.left).succ).congr
  intro w
  constructor
  · intro h x t
    let n := lo (hi w)
    have v := agreeCyl (sample_mem (Cyl x n))
    have r := h (Cyl x n) (ltS.mpr (level_le _ _ ⟨x,rfl⟩))
      (livesL _ _ _ _ ((inter_agree v (fun _ _ => rfl)).mono (leP _ _)) t)
    exact stageL _ _ _ _ _ (fun j d => (v j d).symm) r
  exact fun h j _ => h (sample j)

theorem random_preimage {F : Real M → Real M → Prop}
    (e : PathClass X (fun w => F (evenPart w) (oddPart w)))
    (price : Cost F c) (random : MartinLof X y) : ∃ z, F z y ∧ MartinLof X z := by
  obtain ⟨T,u,t⟩ := e
  have rel (z y) : F z y ↔ ∀ n, bit T (Cyl (join z y) n) = 1 := by
    simpa only [even_join,odd_join] using t (join z y)
  have paid (j n) : stretch (size (Forced X T c j n) n) (S j) ≤ pow n := by
    apply bound (c:=c) _ (RR.Internal.Joint.paid (mark X) (index c j) n)
    apply price n (stage (test X) (index c j) n) _ (stageR _ _ _) (stageL _ _ _)
      (forcedD _ _ _ _ _) (forcedL _ _ _ _ _)
    intro z v f b
    exact b z ((lives_iff _ _ _).mpr (fun k _ a => nz ((((rel _ _).mp f) k).symm.trans a)))
  obtain ⟨j,miss⟩ := (program u c).pass paid random
  let P := fun n z => stage (Exit.treeOpen T) 0 n (join z y) ∨ stage (test X) (index c j) n z
  have d : ChoiceDef M P := fun n z =>
    (stageD (RV.const _) (Num.const _) n (z.join (RV.const _))).or
      (stageD (RV.const _) (Num.const _) n z)
  have l (n) : Local n (P n) := fun a b v =>
    Or.imp (stageL _ _ _ _ _ ((inter_agree v (fun _ _ => rfl)).mono (leP _ _))) (stageL _ _ _ _ _ v)
  have grow (s n) (b : s ≤ n) (z) : P s z → P n z :=
    Or.imp (stage_mono b _) (stage_mono b _)
  apply Classical.byContradiction; intro no
  have all (z) : ∃ n, P n z := by
    apply Classical.byContradiction; intro bad
    apply no
    refine ⟨z,(rel z y).mpr ?_,(test_exact X z).mpr ?_⟩
    · intro i
      apply (bit_cases _ _).resolve_left
      intro v
      obtain ⟨n,f⟩ := (covered _ _ _).mp ((Exit.outside _ _).mpr ⟨i,v⟩)
      exact bad ⟨n,.inl f⟩
    intro hits
    obtain ⟨n,f⟩ := (covered _ _ _).mp (hits (index c j))
    exact bad ⟨n,.inr f⟩
  obtain ⟨n,k⟩ := bounded_stage d l grow all
  exact miss n (fun z g => (k z).resolve_left g)

end Inverse
end MartinLR.Transfer

