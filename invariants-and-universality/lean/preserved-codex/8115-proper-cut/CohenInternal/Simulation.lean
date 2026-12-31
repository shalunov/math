import CohenInternal.Deadline
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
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

variable {X : N M → Real M}
theorem certificatePC (u : Digits y X) (v : Computes (bit y) a) (q : Computes (bit y) b) :
    Check (bit y) (fun i => HaltCert (X i) (a i) (b i)) :=
  (varyingVerified u q.left).both (rowPC q.left v.left (v.right.pair q.right) (kon 0))

theorem certificate_change (h : Agree x y (lo (lo t))) (u : HaltCert x i t) : HaltCert y i t :=
  ⟨Listing.verified_local h u.1,u.2⟩

def simulation (e : N M) (V : Real M) (i t : N M) (z : Real M) :=
  ∃ p, p < t ∧ HaltCert (join V (sample (hi p))) i (lo p) ∧
    writes e (join V z) t (lo (lo (lo p))) (sample (hi p))

theorem simulation_stages (e : N M) (V : Real M) : Stages V (simulation e V) := by
  constructor
  · rintro i t x y a ⟨p,h,r,q⟩
    exact ⟨p,h,r,q.localize (weave (same _ _) a)⟩
  · rintro i t u l z ⟨p,h,r,q⟩
    exact ⟨p,tll h l,r,q.grow l⟩
  unfold simulation
  apply checkSome _ ident.right.left
  have x := Digits.fixed (TLe.refl V)
  exact (certificatePC (x.weave (Digits.word ident.right.right)) ident.left.left ident.right.left).both
    (writesPC e (x.weave (Digits.word ident.left.right.right)) ident.left.right.left
      ident.right.left.left.left (Digits.word ident.right.right))

theorem simulation_sound (u : Runs e (join V s) B) (g : simulation e V i t s) :
    Found (join V B) i t := by
  obtain ⟨p,h,r,q⟩ := g
  exact ⟨lo p,llt (lo_le _) h,certificate_change (weave (same _ _) (flip (writes.unique q u))) r⟩

theorem simulation_complete (u : Runs e (join V s) B) (g : Halts (join V B) i) :
    ∃ t, simulation e V i t s := by
  obtain ⟨q,r⟩ := g
  let p := cp q (Cyl B (lo (lo q)))
  obtain ⟨t,a⟩ := Runs.prefix u (lo (lo q))
  have v := sample_agrees B (lo (lo q))
  refine ⟨plus (S p) t,p,tll (next _) (leP _ _),?_⟩
  simp only [p,lo_cp,hi_cp]
  exact ⟨certificate_change (weave (same _ _) v) r,(a.change v).grow (leQ _ _)⟩

theorem random_down (g : TLe x y) (r : MartinLof y s) : MartinLof x s :=
  fun _ _ u => r _ _ (Computes.trans g u)

/-- The finite correction below is one internal word, also at a
    nonstandard cutoff. The simulation is run on an arbitrary tape. -/
theorem one_jump_bound (v : TLe B (join V s)) (rnd : MartinLof (jump V) s) :
    TLe (jump (join V B)) (join (jump V) B) := by
  obtain ⟨e,u⟩ := program_of_le v
  obtain ⟨f,q,g⟩ := deadlines (simulation_stages e V)
  obtain ⟨l,b⟩ := g s rnd
  have up : TLe (join V B) (join (jump V) B) :=
    join_le ((le_jump V).trans (join_l _ _)) (join_r _ _)
  have h : Check (bit (join (jump V) B)) (fun i => Found (join V B) i (f i)) := by
    unfold Found
    apply checkSome _ (Computes.trans (join_l _ _) q)
    exact certificatePC (Digits.fixed up) ident.left ident.right
  let m := tab l (bit (jump (join V B)))
  apply read_tape
  apply (selectPC (Check.lt ident (kon l)) (Check.eq ((kon m).look ident) (kon 1)) h).congr
  intro i
  by_cases t : i < l
  · simp only [t,ite_true,m,look_tab (bitIn _) t]
  simp only [t,ite_false,jump_spec]
  exact ⟨fun ⟨a,_,w⟩ => ⟨a,w⟩,
    fun k => simulation_sound u (b i ((total l i).resolve_right t) (simulation_complete u k))⟩

theorem double_jump_bound (v : TLe B (join V s)) (rnd : MartinLof (jump (jump V)) s) :
    TLe (jump (jump (join V B))) (join (jump (jump V)) B) := by
  have g := one_jump_bound v (random_down (le_jump _) rnd)
  have a : TLe B (join (jump V) s) :=
    v.trans (join_le ((le_jump V).trans (join_l _ _)) (join_r _ _))
  exact (jump_mono g).trans (one_jump_bound a rnd)

end CohenInternal
