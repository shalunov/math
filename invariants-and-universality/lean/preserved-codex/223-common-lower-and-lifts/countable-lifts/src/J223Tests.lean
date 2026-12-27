import J223Table
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
namespace Plan
variable (P : Plan M)

def test (K v j : M.obj) (w : N M) (t : M.obj) :=
  P.live K (P.tag j) (P.table v t w) →
  P.avail K j (P.table v t w) (degree (P.signal t (P.tag j)))

theorem testD {j t : Γ → M.obj} {w : Γ → N M} (K v : M.obj)
    (a : V A j) (u : V A t) (b : Num A w) :
    D A (fun x => P.test K v (j x) (w x) (t x)) := by
  have k : Num A (fun x => P.tag (j x)) := by unfold tag slot; cp223
  have f := P.tableD (V.const v) u b
  exact (P.liveD K k f).imp (P.availD K a f (V.degree (P.signalD u k)))

theorem test_ae (sec : Sections M) (zero : ZeroOne M)
    (u : P.regular K) (hj : M.mem j P.J) (v : M.obj) (w : N M) :
    Typical M M.omega (P.test K v j w) := by
  obtain ⟨T,h⟩ := band M (slot M P.e' j)
  have sub : M.sub (diff M M.omega T) M.omega := fun _ a => ((diff_spec _ _ _ _).mp a).1
  apply (section_iff sec (countable_omega M) sub (part h)
    (P.testD K v (V.const _) (V.root _) (Num.const _))).mpr
  apply typical_all
  intro r _
  have s (t) := P.table_rest hj h v r t w
  by_cases good : P.live K (P.tag j) (P.table v r w)
  · have a : Into M P.L T (addr M P.q (slot M P.e' j)) :=
      ⟨vaddr _ _ _,fun i _ => inside h P.q i,(into_copy P.hq (slot M P.e' j)).2.2⟩
    apply (pull a (P.avail_ae sec zero u hj good)).imp
    intro t _ g _
    unfold signal
    rw [P.local_index hj,copy_inside h]
    obtain ⟨z,hz,p,f,d⟩ := g
    exact ⟨z,hz,p.chain (s t).rev,f,d⟩
  exact typical_all fun t _ q => (good ((P.live_eq (s t)).mp q)).elim

def passes (K v t : M.obj) :=
  ∀ j, M.mem j P.J → ∀ w, P.test K v j w t

theorem all_tests (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (u : P.regular K) (v : M.obj) : Typical M M.omega (P.passes K v) := by
  apply simultaneous_of_ad ad (countable_omega M) (J:=P.J) ⟨P.e,P.he⟩
    (fun j t => ∀ w, P.test K v j w t)
  · repeat' first | with_reducible apply P.testD | cp223step
  intro j hj
  have c := countable_omega M
  have a := simultaneous_of_ad ad c c (fun i t => P.test K v j (asN M i) t)
    (by apply P.testD <;> fo) (fun _ _ => P.test_ae sec zero u hj v _)
  exact a.imp (fun _ _ g w => by simpa only [asN_v] using g w.v w.ok)

/-- A valid word extends through the next band with a live section
and an actual witness in the closed set for its assigned value. -/
def valid (K v t : M.obj) (n w b : N M) :=
  P.live K (S n) (P.table v t (pushN w b)) ∧
  ∀ j, M.mem j P.J → P.tag j = n →
    ∃ z, M.mem z K ∧ Same M (P.mask (S n)) z (P.table v t (pushN w b)) ∧
      P.out j z = degree (P.signal t n)

theorem validD (K v t : M.obj) {n w b : Γ → N M}
    (a : Num A n) (u : Num A w) (c : Num A b) :
    D A (fun x => P.valid K v t (n x) (w x) (b x)) := by
  unfold valid Same row out Output pushN tag slot
  repeat' first | with_reducible apply P.liveD | with_reducible apply P.tableD
                | with_reducible apply P.maskD | with_reducible apply P.signalD
                | with_reducible apply eqReal | cp223step

theorem extension (u : P.regular K) (g : P.passes K v t) (h : lo w = n)
    (b : P.live K n (P.table v t w)) : ∃ k, P.valid K v t n w k := by
  by_cases e : ∃ j, M.mem j P.J ∧ P.tag j = n
  · obtain ⟨j,hj,rfl⟩ := e
    obtain ⟨z,hz,r,f,a⟩ := g j hj w b
    obtain ⟨k,l⟩ := P.represent v t hj (u _ hz _ hj) a h r
    refine ⟨k,(P.live_eq l).mp f,?_⟩
    intro i hi y
    obtain rfl := P.tag_eq hi hj y
    exact ⟨_,hz,l,a⟩
  have eq : P.mask (S n) = P.mask n := by
    apply M.ext
    intro i
    refine ⟨fun s => byContradiction ?_,P.mono (le_of_lt (next _)) _⟩
    intro q
    obtain ⟨j,hj,l,_⟩ := P.newly s q
    exact e ⟨j,hj,l⟩
  refine ⟨0,?_,fun j hj l => (e ⟨j,hj,l⟩).elim⟩
  unfold live
  rw [eq]
  exact (P.live_eq (n:=n) (by rw [← h]; exact P.table_past _ _ _ _)).mpr b

end Plan
end IU223FO.Path
