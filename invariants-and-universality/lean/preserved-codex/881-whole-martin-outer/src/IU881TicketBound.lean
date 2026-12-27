import IU881TicketPieces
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
variable {ρ : Real M → N M}
def ticketReads (ρ : Real M → N M) (E B : M.obj) (n l : N M) :=
  ∀ x z : Real M, ¬M.mem x.v B → ¬M.mem z.v B → sameRecord d n x z →
    ∀ i, i < l → ((M.mem x.v E ∧ ρ x = i) ↔ (M.mem z.v E ∧ ρ z = i))

theorem ticketReadsD (r : codedTicket M ρ) (E : M.obj) (v : V A f) (t : Num A i) (w : Num A j) :
    D A (fun a => ticketReads d ρ E (f a) (i a) (j a)) := by
  apply D.allR; apply D.allR
  have x := (RV.view (V.last A)).up
  have z := RV.view (V.last A.up)
  apply D.imp (x.v.mem v.up.up).neg
  apply D.imp (z.v.mem v.up.up).neg
  apply D.imp (sameRecordV d t.up.up x z)
  apply D.allN
  have l := Num.norm (V.last A.up.up)
  exact (l.lt w.up.up.up).imp
    (((x.up.v.mem (V.const E)).and ((r x.up).eq l)).iff
      ((z.up.v.mem (V.const E)).and ((r z.up).eq l)))

theorem read_tickets (ad : AD M) (r : codedTicket M ρ)
    (q : ∀ i, BTest M (fun x => M.mem x.v E ∧ ρ x = i)) (l : N M) :
    ∀ k : N M, ∃ B, tiny M d.μ B k ∧ ∃ n, ticketReads d ρ E B n l := by
  apply D.ind (r:=fun j => ∀ k : N M, ∃ B, tiny M d.μ B k ∧ ∃ n, ticketReads d ρ E B n j) _ _ _ l
  · apply D.allN; apply D.ex
    apply D.and (tinyV d.μ (V.last _) (Num.norm (V.last (base M))).up)
    apply D.exN
    exact ticketReadsD d r E (V.last _).up (Num.norm (V.last _)) (Num.norm (V.root M)).up.up.up
  · exact fun k => ⟨_,tiny_empty d.m k,0,fun _ _ _ _ _ j h => (lt0 j h).elim⟩
  intro j h k
  obtain ⟨B,b,i,u⟩ := h (S k)
  obtain ⟨C,c,m,t⟩ := byRecord_test d ad (q j) (S k)
  obtain ⟨n,y,z⟩ := two_depths i m
  refine ⟨_,tiny_pair d.m b c,n,fun x w p f e a l => ?_⟩
  rw [tapeUnion_spec,not_or] at p f
  rcases ltS.mp l with rfl|g
  · exact t x w p.2 f.2 (shorter_record d z e)
  exact u x w p.1 f.1 (shorter_record d y e) a g

theorem limit_tickets (r : codedTicket M ρ)
    (q : ∀ i, BTest M (fun x => M.mem x.v E ∧ ρ x = i)) (k : N M) :
    ∃ B, tiny M d.μ B k ∧ ∃ l, ∀ x, M.mem x.v E → ¬M.mem x.v B → ρ x < l := by
  have u : tapeSequence M (fun i x => M.mem x.v E ∧ ρ x = i) :=
    fun i x => (x.v.mem (V.const E)).and ((r x).eq i)
  obtain ⟨t,g,w⟩ := tape_roster u (fun i => (q i).borel)
  obtain ⟨l,v⟩ := roster_tail_small d.m t k
  refine ⟨_,⟨borel_diff_two ((actualBorel_sigma M).2.2.2 _ t) (prefixUnion_borel t l),v⟩,
    l,fun x p h => ?_⟩
  rw [clopenDiff_spec,← w,tapeSet_real (tape_ex (F:=fun i x => M.mem x.v E ∧ ρ x = i) u)] at h
  obtain ⟨_,i,b,a⟩ := (prefixUnion_spec _ _ _).mp (byContradiction fun y => h ⟨⟨_,p,rfl⟩,y⟩)
  rw [g,tapeSet_real (q i).code] at a
  exact a.2.symm ▸ b

def soundInput (x : Real M) := M.mem x.v (liveTape d) ∧ ∃ i, follows d x i

theorem good_records (t : revealedSystem d) : conullAt d (soundInput d) := by
  obtain ⟨_,_,_,E,e,p⟩ := t
  have h : fullEvent M d.μ (liveTape d) := ⟨live_borel _ _ _,live_tape_full d⟩
  exact conullAnd d ⟨_,h,fun _ b => b⟩ ⟨E,e,fun _ r => (p _ r).2⟩

theorem discard_null (h : fullEvent M d.μ E) (k : N M) :
    ∃ B, tiny M d.μ B k ∧ ∀ x : Real M, ¬M.mem x.v B → M.mem x.v E := by
  have t := (test_mem h.1).neg
  have z := avoids_full d.m t h (fun _ v u => u v)
  exact ⟨_,⟨z.1,z.2.symm ▸ subNil (mesh k)⟩,fun x v =>
    byContradiction fun w => v ((tapeSet_real t.code _).mpr w)⟩

theorem ticket_bound (ad : AD M) (h : revealedSystem d) (r : codedTicket M ρ) (k : N M) :
    ∃ B, tiny M d.μ B k ∧ ∃ n l, (∀ x, ¬M.mem x.v B → soundInput d x ∧ ρ x < l) ∧
      ∀ x z, ¬M.mem x.v B → ¬M.mem z.v B → sameRecord d n x z → ρ x = ρ z := by
  obtain ⟨E,e,q⟩ := ticket_pieces d ad r
  obtain ⟨U,f,p⟩ := good_records d h
  obtain ⟨A,a,u⟩ := discard_null d (full_meet_event d.m e f) (S k)
  obtain ⟨B,b,l,g⟩ := limit_tickets d r q (S (S k))
  obtain ⟨C,c,n,t⟩ := read_tickets d ad r q l (S (S k))
  refine ⟨_,tiny_pair d.m a (tiny_pair d.m b c),n,l,?_,?_⟩
  · intro x v
    rw [tapeUnion_spec,not_or,tapeUnion_spec,not_or] at v
    obtain ⟨y,z⟩ := (tapeMeet_spec _ _ _).mp (u x v.1)
    exact ⟨p x z,g x y v.2.1⟩
  intro x z v w o
  rw [tapeUnion_spec,not_or,tapeUnion_spec,not_or] at v w
  have y := ((tapeMeet_spec _ _ _).mp (u x v.1)).1
  exact ((t x z v.2.2 w.2.2 o _ (g x y v.2.1)).mp ⟨y,rfl⟩).2.symm
end IU881.Freeze.Block.Fourier
