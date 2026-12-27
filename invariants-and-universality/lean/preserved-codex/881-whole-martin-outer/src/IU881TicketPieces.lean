import IU881RecordBorel
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}
attribute [local instance] IU891.Timed.structureOf
open IU821FO (Region Env Residual Rel Total OpenAt Mark markD inCylD)
def codedTicket (M : Model.{u}) (ρ : Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {y : Γ → Real M}, RV A y → Num A (fun t => ρ (y t))

variable {ρ : Real M → N M}
def ticketRelation (ρ : Real M → N M) :=
  cut M (twoTapes M) fun z => (view M (IU881.second M z)).v = (singletonTag (ρ (view M (IU881.first M z)))).v

theorem ticket_spec (r : codedTicket M ρ) (x y : Real M) :
    IU821FO.Rel (ticketRelation ρ) x y ↔ y.v = (singletonTag (ρ x)).v := by
  unfold IU821FO.Rel ticketRelation singletonTag
  dsimp only
  have v := r (RV.view (IU881.firstV (V.root M)))
  rw [mem_cut _ ((RV.view (IU881.secondV (V.root M))).v.eq (v.v.pair v.v)),fst_pair,snd_pair,
    view_eq,view_eq,and_iff_right (show M.mem (M.ordered x.v y.v) (twoTapes M) from
      in_cross ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr y.sub))]

theorem question_open (C : Real M) (i : N M) : BTest M (OpenAt C i) := by
  apply test_ex (J:=fun w x => Mark C i w ∧ InCyl x w)
    (fun j v => (markD (RV.const _) (Num.const _) j).and (inCylD v j))
  intro w
  apply (test_const M _).conj
  apply (test_mem (prefix_borel w)).of_iff
  intro x
  rw [inputCell_spec,view_eq,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub)]

theorem empty_of_budget (d : NativeFair M μ) (e : M.mem E (ActualBorel M))
    (a : Fair M (fun x => ¬M.mem x.v E)) : IU823FO.read M μ E = M.empty := by
  have c := d.1.1.2 _ e
  apply numerical_cut_ext c (numerical_zero M)
  intro q
  refine iff_of_false (fun g => ?_) (M.empty_spec _)
  have sb : M.sub (liftSet M E) (bits M) := fun t h => (bits_spec _).mpr ((liftSet_spec _ _).mp h).1
  obtain ⟨U,u,h,b⟩ := IU891.Timed.Budget.cover d.2 sb
    (a.mono fun x t => fun v => t ((liftSet_real _ _).mp v)) q.den
  have w := IU862.Native.Bridge.pull_borel U
    ((IU891.Timed.borel_iff (IU891.Timed.graph_cantor M)).mpr u)
  have m : M.sub E (IU862.Native.Bridge.pull M U) := by
    intro t r
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp e).1 _ r)
    exact (pull_real _ _).mpr (h _ ((liftSet_real _ _).mpr r))
  exact b ((lifted_strict_iff d u (dyQ q.den 0)).mpr
    (probability_mono d.1 e w m _ (numerical_cut_down c g (mesh_small q))))

theorem ticket_pieces (ad : AD M) (r : codedTicket M ρ) :
    ∃ E, fullEvent M d.μ E ∧ ∀ i, BTest M (fun x => M.mem x.v E ∧ ρ x = i) := by
  have total : Total M (ticketRelation ρ) := fun x => ⟨_,(ticket_spec r x _).mpr rfl⟩
  obtain ⟨G,t⟩ := IU821FO.best_pieces ad (ticketRelation ρ)
  have u : tapeSequence M (Env M G) := fun i v => IU821FO.envD _ i v
  have s : BTest M (Residual M G) := test_all u (fun _ => question_open _ _)
  have z : zeroEvent M d.μ (Residual M G) := ⟨s.borel,empty_of_budget d.m s.borel
    ((thin_to_fair (IU821FO.thin_residual ad total t)).mono
      fun _ h y => h ((tapeSet_real s.code _).mp y))⟩
  refine ⟨_,full_not_zero d.m z,fun i => ?_⟩
  let P := fun j x => ¬ Env M G j x ∧ ρ x = i
  have v : tapeSequence M P := fun j x => (u j x).neg.and ((r x).eq (Num.const i))
  have a (j) : BTest M (P j) := by
    obtain ⟨C,w⟩ := (t j).1
    apply ((question_open (IU821FO.entry M G j) 0).neg.conj (question_open C i)).of_iff
    intro x
    apply and_congr_right
    intro h
    obtain ⟨y,l,f⟩ := w x h
    have e : y = singletonTag (ρ x) := Real.by_mem fun j => by rw [(ticket_spec r x y).mp l]
    rw [← f,e,singleton_tag,eq_comm]
  apply (test_ex v a).of_iff
  intro x
  rw [clopenDiff_spec,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
    tapeSet_real s.code,Residual,not_forall]
  exact ⟨fun ⟨i,h,w⟩ => ⟨⟨i,h⟩,w⟩,fun ⟨⟨i,h⟩,w⟩ => ⟨i,h,w⟩⟩
end IU881.Freeze.Block.Fourier
