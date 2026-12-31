import CohenCut.Levels
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}
variable {T₀ Q₀ : Real M → Prop} {F : N M → Real M → Prop}
open Consumer

theorem levelD (Y : Real M) (d : N M) (i : Num C I) (x : RV C X) :
    D C (fun z => levelTruth Y (X z) d (I z)) := by
  apply D.congr (p:=fun z => ∃ H, Tower (join Y (X z)) d H ∧ bit (entry M H d) (I z) = 1)
  · apply D.ex
    let h := IU823FO.V.last C
    exact (towerD ((RV.const Y).join x.up) (Num.const _) h).and
      ((bitD (entryD h (Num.const _)) i.up).eq (Num.const _))
  intro z
  exact ⟨fun ⟨H,g,l⟩ => ⟨H,g.1,g.2,l⟩,fun ⟨H,a,b,c⟩ => ⟨H,⟨a,b⟩,c⟩⟩

theorem arithD {P : Real M → N M → Prop} (u : Arith y P) :
    ChoiceDef M (fun i r => P r i) := by
  induction u with
  | test h => exact fun i _ => h.localPred i
  | tape => exact fun i x => (bitD x i).eq (Num.const _)
  | oracle h => exact fun i _ => (bitD (RV.const _) i).eq (Num.const _)
  | level d => exact fun i x => levelD _ _ i x
  | neg _ h => exact fun i x => (h i x).neg
  | both _ _ h g => exact fun i x => (h i x).and (g i x)
  | pre _ w h => exact fun i x => h ((FnV.fixed w.1).call i) x
  | exN _ h =>
    intro Γ C I X i x
    apply D.exN
    exact (h (i.up.cp (Num.norm (IU823FO.V.last _))) x.up).congr
      (fun _ => by simp only [lo_cp,hi_cp])

theorem set_of_arith (d : Arith y (fun r _ => T₀ r)) :
    ∃ F : M.obj, ∀ r : Real M, M.mem r.v F ↔ T₀ r := by
  obtain ⟨F,g⟩ := sep (M.power M.omega)
    (arithD d (Num.const 0) (RV.view (IU823FO.V.root M)))
  refine ⟨F,fun r => ?_⟩
  rw [g,and_iff_right ((M.power_spec _ _).mpr r.sub),view_eq]

theorem fair_of_small {H : M.obj} (h : ∀ r : Real M, M.mem r.v H ↔ T₀ r)
    (a : NullClass T₀) : FairNull M H := by
  obtain ⟨E,d,g⟩ := a
  intro n
  obtain ⟨U,p⟩ := mark_set (fun _ w => Mark E (S n) w)
    (markD (RV.const _) (Num.const _) (Num.norm (IU823FO.V.root M)).hi)
  refine ⟨U,fun t => ?_,fun r u => ?_⟩
  · have e : Hit U 0 t = Hit E (S n) t := by funext w; simp only [Hit,p]
    rw [charge,e]
    exact (small_iff E).mp d (S n) t
  obtain ⟨w,v,m⟩ := g r ((h _).mp u) (S n)
  exact ⟨w,(p _ _).mpr v,m⟩

theorem small_of_fair (dc : DC M) {H : M.obj} (h : ∀ r : Real M, M.mem r.v H ↔ T₀ r)
    (a : FairNull M H) : NullClass T₀ := by
  obtain ⟨E,d,g⟩ := pack_null dc a
  refine ⟨E,(small_iff _).mpr (fun i t => ?_),fun r v => g r ((h r).mpr v)⟩
  have l := d i t
  rw [stretch_s] at l
  exact ll (leP _ _) l

/-- Book formulation by avoidance of actual sets of M with native
FairNull certificates, using all arithmetic levels and every name. -/
def ArithmeticRandom (Y r : Real M) :=
  ∀ y, degree y = degree Y → ∀ H : M.obj, Arith y (fun z _ => M.mem z.v H) →
    FairNull M H → ¬M.mem r.v H

theorem random_to_AR (u : ArithmeticRandom y r) : AR y r := by
  intro x d P g p a
  obtain ⟨H,h⟩ := set_of_arith g
  exact u x d H (g.congr fun z _ => (h z).symm) (fair_of_small h p) ((h _).mpr a)

theorem random_iff_AR (dc : DC M) (y r : Real M) : ArithmeticRandom y r ↔ AR y r :=
  ⟨random_to_AR,fun u x d _ h t => u x d _ h (small_of_fair dc (fun _ => Iff.rfl) t)⟩

end CohenCut
