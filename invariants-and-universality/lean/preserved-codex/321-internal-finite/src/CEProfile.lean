import CEConverse
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def sel (M : Model.{u}) (z a b : M.obj) := if fst M z = M.empty then a else b
def pcs (M : Model.{u}) (n m : M.obj) :=
  un M (img M n (M.ordered M.empty)) (img M m (M.ordered M.one))
def slot (M : Model.{u}) (w v z : M.obj) := read M (sel M z w v) (snd M z)
def profile (M : Model.{u}) (R z : M.obj) :=
  cut M R fun t => M.mem (snd M z) (sel M z (fst M t) (snd M t))
def slots (M : Model.{u}) (n m R : M.obj) := img M (pcs M n m) (profile M R)

theorem dsel (p : V A f) (q : V A g) (r : V A h) :
    V A (fun x => sel M (f x) (g x) (h x)) := by unfold sel; bk
theorem dpcs (p : V A f) (q : V A g) : V A (fun x => pcs M (f x) (g x)) := by
  unfold pcs; bk
theorem dslot (p : V A f) (q : V A g) (r : V A h) :
    V A (fun x => slot M (f x) (g x) (h x)) := by
  unfold slot; apply V.rd; · apply dsel <;> bk
  bk
theorem dprofile (p : V A f) (q : V A g) : V A (fun x => profile M (f x) (g x)) := by
  unfold profile; repeat' first | bstep | with_reducible apply dsel
theorem dslots (p : V A f) (q : V A g) (r : V A h) :
    V A (fun x => slots M (f x) (g x) (h x)) := by
  unfold slots; apply dimg (dpcs p q); apply dprofile <;> bk
syntax "pstep" : tactic
macro_rules
  | `(tactic| pstep) => `(tactic| first
    | bstep | with_reducible apply dsel | with_reducible apply dpcs | with_reducible apply dslot
    | with_reducible apply dprofile | with_reducible apply dslots | with_reducible apply dtuples)
macro "pf" : tactic => `(tactic| repeat' pstep)

variable {n m w v r R i j : M.obj}
theorem one_ne (M : Model.{u}) : M.one ≠ M.empty := fun h => sn (M:=M) 0 (N.ext h)
theorem mem_pcs (n m z : M.obj) :
    M.mem z (pcs M n m) ↔ (∃ i, M.mem i n ∧ z = M.ordered M.empty i) ∨
      ∃ j, M.mem j m ∧ z = M.ordered M.one j := by
  rw [pcs,mem_un,mem_img _ (by bk),mem_img _ (by bk)]
theorem mem_slots (n m R d : M.obj) :
    M.mem d (slots M n m R) ↔ ∃ z, M.mem z (pcs M n m) ∧ d = profile M R z :=
  mem_img _ (f:=profile M R) (by pf) _
theorem slot_small (n m : N M) (R : M.obj) : Small M (slots M n.v m.v R) :=
  (((nsmall n).image (p:=M.ordered M.empty) (by bk)).union
    ((nsmall m).image (p:=M.ordered M.one) (by bk))).image (p:=profile M R) (by pf)
theorem mem_profile (R z a b : M.obj) :
    M.mem (M.ordered a b) (profile M R z) ↔
      M.atPair R a b ∧ M.mem (snd M z) (sel M z a b) := by
  rw [profile,mem_cut _ (by pf),fst_ord,snd_ord]; rfl

theorem bitSlot (h : M.mem z (pcs M n m)) (w v r : M.obj) :
    M.mem (snd M z) (sel M z (col M n w r) (col M m v r)) ↔ M.mem r (slot M w v z) := by
  rcases (mem_pcs _ _ _).mp h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    simp [sel,slot,one_ne,mem_col,hi]
theorem slotListed (h : M.mem z (pcs M n m)) (p : Tuple M n w) (q : Tuple M m v) :
    Listed M (slot M w v z) := by
  rcases (mem_pcs _ _ _).mp h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · simpa [slot,sel] using p.2 _ hi
  · simpa [slot,sel,one_ne] using q.2 _ hi

theorem profile_same (n m : N M) (p : Tuple M n.v w) (q : Tuple M m.v v)
    (l : M.mem i (pcs M n.v m.v)) (k : M.mem j (pcs M n.v m.v)) :
    profile M (joint M n.v m.v w v) i = profile M (joint M n.v m.v w v) j ↔
      slot M w v i = slot M w v j := by
  let R := joint M n.v m.v w v
  constructor
  · intro e; apply M.ext; intro z
    by_cases hz : M.sub z M.omega
    · have h := (in_joint n.v m.v w v).2.2.2 _ hz
      have b := mem_profile R i (col M n.v w z) (col M m.v v z)
      unfold R at b
      rw [e,mem_profile,and_iff_right h,and_iff_right h,bitSlot l,bitSlot k] at b
      exact b.symm
    · exact ⟨fun t => (hz ((M.power_spec _ _).mp ((slotListed l p q).1 _ t))).elim,
        fun t => (hz ((M.power_spec _ _).mp ((slotListed k p q).1 _ t))).elim⟩
  intro e
  let test := fun a b => M.mem (snd M i) (sel M i a b) ↔ M.mem (snd M j) (sel M j a b)
  let U := rel M (M.power n.v) (M.power m.v) test
  have atU (a b) : M.atPair U a b ↔ M.mem a (M.power n.v) ∧ M.mem b (M.power m.v) ∧ test a b :=
    at_rel _ _ _ _ (by unfold test; pf)
  have top (z) (h : M.mem z (pcs M n.v m.v)) : M.mem (snd M z) (sel M z n.v m.v) := by
    rcases (mem_pcs _ _ _).mp h with ⟨_,h,rfl⟩|⟨_,h,rfl⟩ <;> simp [sel,one_ne] <;> assumption
  have meet (z a b c d : M.obj) :
      M.mem (snd M z) (sel M z (cap M a c) (cap M b d)) ↔
      M.mem (snd M z) (sel M z a b) ∧ M.mem (snd M z) (sel M z c d) := by
    unfold sel; split <;> rw [mem_cap]
  have good : Meets M n.v m.v w v U := by
    refine ⟨(atU _ _).mpr ⟨(M.power_spec _ _).mpr (emsub _),(M.power_spec _ _).mpr (emsub _),?_⟩,
      (atU _ _).mpr ⟨(M.power_spec _ _).mpr (subrefl _),(M.power_spec _ _).mpr (subrefl _),
        iff_of_true (top i l) (top j k)⟩,?_,?_⟩
    · simp [test,sel,M.empty_spec]
    · intro a b c d u t
      obtain ⟨a',b',f⟩ := (atU _ _).mp u
      have g := ((atU _ _).mp t).2.2
      apply (atU _ _).mpr
      refine ⟨(M.power_spec _ _).mpr (subtrans (cap_sub _ _) ((M.power_spec _ _).mp a')),
        (M.power_spec _ _).mpr (subtrans (cap_sub _ _) ((M.power_spec _ _).mp b')),?_⟩
      unfold test; rw [meet,meet]; exact and_congr f g
    · intro r _
      refine (atU _ _).mpr ⟨(M.power_spec _ _).mpr (col_sub _ _ _),
        (M.power_spec _ _).mpr (col_sub _ _ _),?_⟩
      unfold test; rw [bitSlot l,bitSlot k,e]
  apply M.ext; intro z
  by_cases h : M.mem z R
  · obtain ⟨a,b,_,_,rfl⟩ := (mem_prod _ _ _).mp ((joint_link n m w v).typed _ h)
    rw [mem_profile,mem_profile]
    exact and_congr_right fun _ => ((atU _ _).mp (((mem_joint _ _ _ _ _).mp h).2 U good)).2.2
  · unfold profile; rw [mem_cut _ (by pf),mem_cut _ (by pf)]
    unfold R at h; simp [h]

def collapse (M : Model.{u}) (n m R w v d : M.obj) :=
  pick M.empty fun x => ∃ z, M.mem z (pcs M n m) ∧ d = profile M R z ∧ x = slot M w v z
def compact (M : Model.{u}) (n m R w v : M.obj) :=
  graph M (slots M n m R) (collapse M n m R w v)
theorem dcollapse (n m R w v : M.obj) : V (base M) (collapse M n m R w v) := by
  unfold collapse; apply V.pick <;> pf
theorem read_compact (n m : N M) (p : Tuple M n.v w) (q : Tuple M m.v v)
    (h : M.mem i (pcs M n.v m.v)) (e : R = joint M n.v m.v w v) :
    read M (compact M n.v m.v R w v) (profile M R i) = slot M w v i := by
  rw [compact,read_graph (dcollapse _ _ _ _ _) ((mem_slots _ _ _ _).mpr ⟨i,h,rfl⟩)]
  subst R; unfold collapse
  apply pick_spec
  · exact ⟨i,h,rfl,rfl⟩
  · rintro _ ⟨z,hz,d,rfl⟩; exact (profile_same n m p q h hz).mp d |>.symm
def Distinct (M : Model.{u}) (D t : M.obj) :=
  ∀ i j, M.mem i D → M.mem j D → read M t i = read M t j → i = j
theorem compact_valid (n m : N M) (p : Tuple M n.v w) (q : Tuple M m.v v)
    (e : R = joint M n.v m.v w v) :
    Tuple M (slots M n.v m.v R) (compact M n.v m.v R w v) ∧
    Distinct M (slots M n.v m.v R) (compact M n.v m.v R w v) := by
  refine ⟨⟨graph_canon _ (dcollapse _ _ _ _ _),?_⟩,?_⟩
  · intro d hd; obtain ⟨i,h,rfl⟩ := (mem_slots _ _ _ _).mp hd
    rw [read_compact n m p q h e]; exact slotListed h p q
  · intro a b ha hb
    obtain ⟨i,h,rfl⟩ := (mem_slots _ _ _ _).mp ha
    obtain ⟨j,k,rfl⟩ := (mem_slots _ _ _ _).mp hb
    rw [read_compact n m p q h e,read_compact n m p q k e,e]
    exact (profile_same n m p q h k).mpr
end CE321
