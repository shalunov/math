import IU881EventStable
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

def binAt (P : Real M → M.obj) (k i : N M) := railPiece P (IU882.C M) k i

def binsStable (P : Real M → M.obj) (B : M.obj) (k n j : N M) :=
  ∀ i : N M, i < j → ∀ x z : Real M, ¬ M.mem x.v B → ¬ M.mem z.v B →
    Cyl x n = Cyl z n → (M.mem x.v (binAt P k i) ↔ M.mem z.v (binAt P k i))

theorem binsD (h : UnitRail M P) (k : N M) (p : V A f) (t : Num A i) (w : Num A j) :
    D A (fun x => binsStable P (f x) k (i x) (j x)) := by
  apply D.allN
  have b := Num.norm (V.last A)
  apply D.imp (b.lt w.up)
  apply D.allR; apply D.allR
  have x := (RV.view (V.last A.up)).up
  have y := RV.view (V.last A.up.up)
  have a := (railPieceV h.r (IU882.C M) (Num.const k) b).up.up
  exact (x.v.mem p.up.up.up).neg.imp ((y.v.mem p.up.up.up).neg.imp
    (((cylD x t.up.up.up).eq (cylD y t.up.up.up)).imp ((x.v.mem a).iff (y.v.mem a))))

theorem stable_bins (d : NativeFair M μ) (h : UnitRail M P) (k j : N M) :
    ∀ l : N M, ∃ B, tiny M μ B l ∧ ∃ n, binsStable P B k n j := by
  apply D.ind (r:=fun i => ∀ l : N M, ∃ B, tiny M μ B l ∧ ∃ n, binsStable P B k n i) _ _ _ j
  · apply D.allN; apply D.ex
    apply D.and (tinyV μ (V.last _) (Num.norm (V.last (base M))).up)
    apply D.exN
    exact binsD h k (V.last _).up (Num.norm (V.last _)) (Num.norm (V.root M)).up.up.up
  · exact fun l => ⟨_,tiny_empty d l,0,fun _ g => (lt0 _ g).elim⟩
  intro i ih l
  obtain ⟨B,b,s,g⟩ := ih (S l)
  obtain ⟨C,c,t,f⟩ := stable_borel d (rail_piece h.r (actualBorel_sigma M).2.1 k i) (S l)
  obtain ⟨n,u,v⟩ := two_depths s t
  refine ⟨_,tiny_pair d b c,n,fun a w x z hx hz eq => ?_⟩
  rw [tapeUnion_spec,not_or] at hx hz
  rcases ltS.mp w with rfl|w
  · exact f x z hx.2 hz.2 (lower_cell v eq)
  exact g a w x z hx.1 hz.1 (lower_cell u eq)

def chooseBin (P : Real M → M.obj) (B : M.obj) (k n a : N M) :=
  pick 0 fun i => i < pow k ∧ ∃ z : Real M, ¬ M.mem z.v B ∧ Cyl z n = a ∧ M.mem z.v (binAt P k i)

theorem chooseBinV (h : UnitRail M P) (B : M.obj) (k n : N M) (a : Num A i) :
    Num A (fun t => chooseBin P B k n (i t)) := by
  apply Num.pick
  have b := Num.norm (V.last A)
  apply D.and (b.lt (Num.const _))
  apply D.exR
  have x := RV.view (V.last A.up)
  exact (x.v.mem (V.const _)).neg.and (((cylD x (Num.const _)).eq a.up.up).and
    (x.v.mem (railPieceV h.r _ (Num.const _) b.up)))

theorem chooseBinBound (P : Real M → M.obj) (B : M.obj) (k n a : N M) :
    chooseBin P B k n a < pow k := by
  unfold chooseBin
  let f := fun i => i < pow k ∧ ∃ z : Real M, ¬ M.mem z.v B ∧ Cyl z n = a ∧ M.mem z.v (binAt P k i)
  rcases (pick_iff 0 f _).mp rfl with a|a
  · exact a.1.1
  exact a.1.symm ▸ pow_pos _

def localRail (P : Real M → M.obj) (B : M.obj) (k n : N M) (x : Real M) :=
  gridCut k (chooseBin P B k n (Cyl x n))

theorem rail_localized (P : Real M → M.obj) (B : M.obj) (k n : N M)
    (x z : Real M) (e : Cyl x n = Cyl z n) : localRail P B k n x = localRail P B k n z := by
  rw [localRail,localRail,e]

theorem unit_local (h : UnitRail M P) (B : M.obj) (k n : N M) : UnitRail M (localRail P B k n) := by
  have v : ∀ {Γ : Type u} {A : Ctx M Γ} {y : Γ → Real M}, RV A y →
      V A (fun i => localRail P B k n (y i)) :=
    fun t => gridV (Num.const k) (chooseBinV h B k n (cylD t (Num.const _)))
  refine ⟨⟨v,fun _ => grid_mem _ _,fun q => ?_⟩,
    fun x => grid_le_one k (.inr (chooseBinBound P B k n (Cyl x n)))⟩
  have r : IU821FO.Region M (fun x => cutHas (localRail P B k n x) q) := fun t => (V.const _).mem (v t)
  apply local_borel
  refine ⟨fun _ g => ((tapeSet_mem r _).mp g).1,n,fun x z e => ?_⟩
  rw [tapeSet_real r,tapeSet_real r,rail_localized _ _ _ _ _ _ (cyl_eq e)]

theorem local_bounds (h : UnitRail M P) (t : binsStable P B k n (pow k)) (u : ¬ M.mem x.v B) :
    M.sub (localRail P B k n x) (P x) ∧ M.sub (P x) (CutAdd M (localRail P B k n x) (mesh k)) := by
  have z := (actualBorel_sigma M).2.1
  obtain ⟨i,⟨l,w,a,b⟩,_⟩ := layer_unique h.r h.b z k x ((M.power_spec _ _).mpr x.sub)
  rw [(layer_graph h.r z k).2 i l] at w
  have v : chooseBin P B k n (Cyl x n) = i := by
    apply pick_spec ⟨l,x,u,rfl,w⟩
    rintro j ⟨g,y,r,e,s⟩
    have f := (t _ g y x r u e).mp s
    rcases total j i with (rfl|p)|p
    · rfl
    · exact (rail_disjoint h.r _ k j i p x.v f w).elim
    exact (rail_disjoint h.r _ k i j p x.v w f).elim
  rw [localRail,v]; exact ⟨a,b⟩
end IU881.Freeze.Block.Fourier
