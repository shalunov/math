import FirstJump.Minima.Internal.Sections
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

open RR.Internal.Joint

/-- Section-wise universality for the actual computable table, with
one numerical translation valid at every internal test level. -/
theorem universal (x : Real M) :
    TLe (test x) x ∧ Budget (test x) ∧
    (∀ j z, JointOpen x j z ↔ OpenAt (test x) j z) ∧
    (∀ r, MartinLof x r ↔ ¬AllOpen (test x) r) := by
  refine ⟨test_computable _,paid (mark x),exact_open (mark x),fun r => ?_⟩
  constructor
  · intro h t
    obtain ⟨j,q⟩ := h _ _ (emitAllPC (test_computable _)) (registers _) (paid (mark _))
    exact q (t j)
  intro e p U g v b
  obtain ⟨j,t⟩ := Classical.not_forall.mp e
  obtain ⟨k,d⟩ := captures (mark x) g v b
  exact ⟨_,fun w => t (d j r w)⟩

theorem avoid_stage (h : ∀ n, ¬stage (test y) j n x) : MartinLof y x := by
  apply ((universal y).2.2.2 x).mpr
  intro z
  obtain ⟨n,t⟩ := (covered _ _ _).mp (z j)
  exact h n t

theorem check_universal {X Z : N M → Real M} (u : Accessible (bit y) X)
    (v : Accessible (bit y) Z) (j : Computes (bit y) a) (n : Computes (bit y) b) :
    Check (bit y) (fun i => stage (test (X i)) (a i) (b i) (Z i)) := by
  apply (stage_check (u.cylinder n) j n (v.cylinder n)).congr
  intro i
  rw [← same_stage (agreeCyl (sample_mem (Cyl (X i) (b i))))]
  have h := agreeCyl (sample_mem (Cyl (Z i) (b i)))
  exact ⟨stageL _ _ _ _ _ (fun _ l => (h _ l).symm),stageL _ _ _ _ _ h⟩

theorem PairRandom.second (h : PairRandom y x z) : MartinLof (join y x) z := by
  let P := fun j n x z => stage (test (join y x)) j n z
  have g : PairStages y P := by
    constructor
    · intro j n a b u v e t p
      have f := inter_agree (x:=y) (y:=y) (fun _ _ => rfl) e
      exact (same_stage (f.mono (leP n n)) j v).mp (stageL _ _ _ _ _ t p)
    · exact fun _ _ _ l _ _ p => stage_mono l _ p
    exact check_universal ((accessSelf y).weave (sampleAccess ident.right.right.left))
      (sampleAccess ident.right.right.right) ident.left ident.right.left
  have b : Paid P := fun j n =>
    (g.grid j n).paid (fun a => (universal (join y a)).2.1 j n)
  obtain ⟨j,t⟩ := h P g b
  exact avoid_stage (j:=j) t

theorem PairRandom.first (h : PairRandom y x z) : MartinLof y x :=
  fun _ _ c => h.swap.second _ _ (Computes.trans (join_l _ _) c)

theorem PairRandom.join_random (h : PairRandom y x z) : MartinLof y (join x z) := by
  let P := fun j n x z => stage (test y) j n (join x z)
  have g : PairStages y P := by
    constructor
    · exact fun _ n _ _ _ _ e t =>
        stageL _ _ _ _ _ ((inter_agree e t).mono (leP n n))
    · exact fun _ _ _ l _ _ p => stage_mono l _ p
    exact check_universal (accessSelf y) ((sampleAccess ident.right.right.left).weave
      (sampleAccess ident.right.right.right)) ident.left ident.right.left
  have b : Paid P := by
    intro j n
    apply ll _ ((universal y).2.1 j (ev n))
    apply stretch_mono
    apply size_mono (g.grid _ _).unary (stageR _ _ _) _
    intro w p
    simp only [interleave,P,join_parts] at p
    exact stage_mono (leP _ _) _ p
  obtain ⟨j,t⟩ := h P g b
  exact avoid_stage (j:=j) t

theorem vanLambalgen :
    MartinLof y (join x z) ↔ MartinLof y x ∧ MartinLof (join y x) z :=
  ⟨fun h => ⟨(pair_of_join h).first,(pair_of_join h).second⟩,
   fun h => (pair_of_random h.1 h.2).join_random⟩

theorem vanLambalgen_rev :
    MartinLof y (join x z) ↔ MartinLof y z ∧ MartinLof (join y z) x :=
  ⟨fun h => ⟨(pair_of_join h).swap.first,(pair_of_join h).swap.second⟩,
   fun h => (pair_of_random h.1 h.2).swap.join_random⟩

theorem swap_random (u : MartinLof y x) (v : MartinLof (join y x) z) :
    MartinLof (join y z) x := (pair_of_random u v).swap.second

theorem ae_random (u : MartinLof y x) :
    ∃ F : M.obj, M.sub F (M.power M.omega) ∧ FairNull M F ∧
      ∀ z : Real M, ¬M.mem z.v F → MartinLof (join y z) x := by
  obtain ⟨F,a,e,t⟩ := internal_conull (join y x)
  exact ⟨F,a,t,fun z h => swap_random u (not_not.mp (fun p => h ((e z).mpr p)))⟩

theorem random_not_le (u : MartinLof y x) : ¬TLe x y := by
  intro d
  let f := fun i => cp 1 (Cyl x (S (S (lo i))))
  have t : Computes (bit y) f :=
    (kon 1).pair (Computes.tab (r:=fun _ => bit x) ident.left.succ.succ
      (Computes.ap d ident.right))
  obtain ⟨U,e⟩ := represents t.1
  have a (j w) : Mark U j w ↔ Cyl x (S (S j)) = w := by
    rw [e]
    simp only [f,lo_cp]
    exact ⟨fun ⟨_,p⟩ => (cp_inj p).2,fun h => ⟨0,by rw [h]⟩⟩
  have s : RR.Internal.Sparse U := by
    constructor
    · intro j w h
      rw [← (a _ _).mp h,Cyl,lo_tab]
      exact next _
    exact fun j w v h k _ => ((a j w).mp h).symm.trans ((a j v).mp k)
  obtain ⟨j,p⟩ := u f U t e s.budget
  exact p ⟨_,(a j _).mpr rfl,own _ _⟩

end FirstJump.Minima.Internal
