import IU881DegreeRecords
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
variable {P₁ P₂ : Real M → Prop} {Z₀ : N M → Real M → Prop}
def sameRecord (n : N M) (x z : Real M) :=
  (∃ i, follows d x i) ∧ (∃ i, follows d z i) ∧ tagOf d x = tagOf d z ∧
    Cyl (observes d x) n = Cyl (observes d z) n

theorem sameRecordV {v : Γ → Real M} (h : Num A i) (r : RV A y) (s : RV A v) :
    D A (fun t => sameRecord d (i t) (y t) (v t)) :=
  (tape_ex (F:=fun i x => follows d x i) (fun i y => followsD d y i) r).and
    ((tape_ex (F:=fun i x => follows d x i) (fun i y => followsD d y i) s).and
    (((tagOfV d r).eq (tagOfV d s)).and
    ((cylD (observationV _ _ r) h).eq (cylD (observationV _ _ s) h))))

theorem shorter_record (h : n ≤ k) (t : sameRecord d k x z) : sameRecord d n x z :=
  ⟨t.1,t.2.1,t.2.2.1,lower_cell h t.2.2.2⟩

def byRecord (P₁ : Real M → Prop) :=
  ∀ k : N M, ∃ E, tiny M d.μ E k ∧ ∃ n, ∀ x z : Real M, ¬M.mem x.v E →
    ¬M.mem z.v E → sameRecord d n x z → (P₁ x ↔ P₁ z)

theorem byRecordD (t : tapeSequence M Z₀) (u : Num A i) :
    D A (fun a => byRecord d (Z₀ (i a))) := by
  apply D.allN; apply D.ex
  apply D.and (tinyV d.μ (V.last _) (Num.norm (V.last A)).up)
  apply D.exN; apply D.allR; apply D.allR
  have x := (RV.view (V.last A.up.up.up)).up
  have y := RV.view (V.last A.up.up.up.up)
  have n := (Num.norm (V.last A.up.up)).up.up
  have b := (V.last A.up).up.up.up
  have v := u.up.up.up.up.up
  exact (x.v.mem b).neg.imp ((y.v.mem b).neg.imp ((sameRecordV d n x y).imp ((t v x).iff (t v y))))

theorem trivial_test (h : ∀ x z, sameRecord d n x z → (P₁ x ↔ P₁ z)) :
    byRecord d P₁ := fun k => ⟨_,tiny_empty d.m k,n,fun x z _ _ => h x z⟩

variable {d}
theorem byRecord.congr (s : byRecord d P₁)
    (t : ∀ x, (∃ i, follows d x i) → (P₁ x ↔ P₂ x)) : byRecord d P₂ := by
  intro k
  obtain ⟨E,v,n,h⟩ := s k
  exact ⟨E,v,n,fun x z p q e => (t x e.1).symm.trans ((h x z p q e).trans (t z e.2.1))⟩

theorem byRecord.neg (s : byRecord d P₁) : byRecord d (fun x => ¬P₁ x) := by
  intro k
  obtain ⟨E,v,n,h⟩ := s k
  exact ⟨E,v,n,fun x z p q e => not_congr (h x z p q e)⟩

theorem byRecord.conj (s : byRecord d P₁) (t : byRecord d P₂) : byRecord d (fun x => P₁ x ∧ P₂ x) := by
  intro k
  obtain ⟨E,v,n,h⟩ := s (S k)
  obtain ⟨F,u,m,g⟩ := t (S k)
  obtain ⟨l,y,z⟩ := two_depths n m
  refine ⟨_,tiny_pair d.m v u,l,fun x w p q e => ?_⟩
  rw [tapeUnion_spec,not_or] at p q
  exact and_congr (h _ _ p.1 q.1 (shorter_record d y e)) (g _ _ p.2 q.2 (shorter_record d z e))

theorem byRecord.disj (s : byRecord d P₁) (t : byRecord d P₂) : byRecord d (fun x => P₁ x ∨ P₂ x) :=
  (s.neg.conj t.neg).neg.congr (fun _ _ => by tauto)

variable (d)
theorem byRecord_ex (v : tapeSequence M Z₀) (u : ∀ i, BTest M (Z₀ i))
    (g : ∀ i, byRecord d (Z₀ i)) : byRecord d (fun x => ∃ i, Z₀ i x) := by
  let R := fun n x => ∃ i : N M, i < n ∧ Z₀ i x
  have r : tapeSequence M R := fun n x => D.exN
    (((Num.norm (V.last _)).lt n.up).and (v (Num.norm (V.last _)) x.up))
  have b (n) : byRecord d (R n) := by
    apply D.ind (r:=fun i => byRecord d (R i)) (byRecordD d r (Num.norm (V.root M))) _ _ n
    · apply trivial_test d (n:=0)
      exact fun _ _ _ => iff_of_false (fun ⟨i,p,_⟩ => lt0 i p) (fun ⟨i,p,_⟩ => lt0 i p)
    intro i h
    apply (h.disj (g i)).congr
    intro x _
    constructor
    · rintro (⟨j,w,y⟩|y)
      · exact ⟨j,ltS.mpr (.inr w),y⟩
      exact ⟨i,next _,y⟩
    rintro ⟨j,w,y⟩
    rcases ltS.mp w with rfl|q
    · exact .inr y
    exact .inl ⟨j,q,y⟩
  obtain ⟨h,w,y⟩ := tape_roster v (fun i => (u i).borel)
  intro k
  obtain ⟨i,t⟩ := roster_tail_small d.m h (S k)
  obtain ⟨E,e,n,q⟩ := b i (S k)
  let U := RosterUnion M (tapeRoster M Z₀)
  let T := ClopenDiff M U (PrefixUnion M (tapeRoster M Z₀) i)
  have a (x : Real M) (f : ¬M.mem x.v T) : (∃ i, Z₀ i x) ↔ R i x := by
    refine ⟨fun l => ?_,fun ⟨j,_,m⟩ => ⟨j,m⟩⟩
    have c : M.mem x.v U := by rw [show U = _ from y.symm]; exact (tapeSet_real (tape_ex v) _).mpr l
    obtain ⟨_,j,l,p⟩ := (prefixUnion_spec _ _ _).mp
      (byContradiction fun o => f ((clopenDiff_spec _ _ _).mpr ⟨c,o⟩))
    rw [w,tapeSet_real (u j).code] at p
    exact ⟨j,l,p⟩
  have z : tiny M d.μ T (S k) :=
    ⟨borel_diff_two ((actualBorel_sigma M).2.2.2 _ h) (prefixUnion_borel h i),t⟩
  refine ⟨_,tiny_pair d.m e z,n,fun x y p o l => ?_⟩
  rw [tapeUnion_spec,not_or] at p o
  exact (a x p.2).trans ((q x y p.1 o.1 l).trans (a y o.2).symm)
end IU881.Freeze.Block.Fourier
