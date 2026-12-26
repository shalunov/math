import PlacementsJoin224
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

open IU823FO.Machine
variable {F K w : M.obj}

theorem countRange (g : M.obj) :
    ∃ C, CountableIn M C ∧ ∀ n : N M, M.mem (read M g n.v) C := by
  obtain ⟨C,h⟩ := replace M.omega ((V.const g).rd (V.root _))
  let P := fun x (n : N M) => x = read M g n.v
  let Q := fun x z => ∃ n : N M, z = n.v ∧ Smallest (P x) n
  let v := fun x => pick M.empty (Q x)
  have d : V (base M) v := by
    apply V.pick (r:=Q) (V.const _); unfold Q Smallest P; fo
  have e (x) (hx : M.mem x C) : ∃ n : N M, v x = n.v ∧ x = read M g n.v := by
    obtain ⟨y,hy,k⟩ := (h x).mp hx
    obtain ⟨n,hn⟩ := least (P:=P x) (by unfold P; fo) ⟨⟨y,hy⟩,k⟩
    refine ⟨n,pick_spec (p:=Q x) ⟨n,rfl,hn⟩ ?_,hn.1⟩
    rintro _ ⟨m,rfl,u⟩
    rw [u.eq hn]
  refine ⟨C,⟨array M C v,?_,?_⟩,fun n => (h _).mpr ⟨n.v,n.ok,rfl⟩⟩
  · intro x hx
    obtain ⟨n,u,_⟩ := e x hx
    rw [array_read (array_spec d) hx,u]; exact n.ok
  intro x y hx hy z
  obtain ⟨n,u,rfl⟩ := e x hx
  obtain ⟨k,t,rfl⟩ := e y hy
  rw [array_read (array_spec d) hx,array_read (array_spec d) hy,u,t] at z
  rw [z]

theorem representatives (fin : FiniteIn M F) (b r : M.obj) :
    ∃ C, CountableIn M C ∧ ∀ w, Rows M F w → draw M F b w = draw M F b r → M.mem w C := by
  let p := fun i => degree (X M b r i)
  have v : V (base M) p := by unfold p X IU222FO.row; fu
  obtain ⟨B,h⟩ := replace F v
  have d : DegreeSet M B := by
    intro z hz; obtain ⟨i,_,rfl⟩ := (h _).mp hz; exact ⟨_,rfl⟩
  obtain ⟨g,seq,u⟩ := lower_roster (fin_image fin v h) d
  obtain ⟨n,e,k⟩ := fin
  obtain ⟨t,ht⟩ := seq_exists M (f:=fun j => M.ordered (read M e (lo j).v)
    (read M g (hi j).v)) (by fu)
  obtain ⟨C,c,s⟩ := countRange (M:=M) t
  refine ⟨_,heads_countable c,fun w hw eq => (head_spec _ _ _).mpr ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := (hw _).mp hz
    have l : degree (X M b w i) = p i := by
      rw [← array_read (drawn M F b w) hi,eq,array_read (drawn M F b r) hi]
    obtain ⟨m,hm⟩ := (u (row M w i)).mp
      ⟨X M b w i,(h _).mpr ⟨i,hi,l⟩,join_r _ _⟩
    obtain ⟨j,_,hj⟩ := (k _).mp hi
    have a := s (cp j m)
    rw [ht,lo_cp,hi_cp,hj,seq_read seq m hm] at a
    exact a
  exact fin_image ⟨n,e,k⟩ (f:=fun i => M.ordered i (row M w i).v)
    (by unfold IU222FO.row; fu) hw

def Good (M : Model.{u}) (I K F w : M.obj) :=
  ¬ Typical M (diff M I F) fun z => ¬ M.mem (splice M I F w z) K

def Extend (M : Model.{u}) (I K b F i x : M.obj) :=
  let E := erase M F i
  ∀ w, Rows M E w → draw M E b w = IU224.restrict M E x → Good M I K E w →
    ∃ y, Good M I K F (splice M F E w y) ∧ degree (X M b y i) = read M x i

macro "pr224" : tactic => `(tactic| repeat' first
  | with_reducible apply d_diff | with_reducible apply IU224.graphV | fc1)

theorem sat (m : FairFacts M) (c : CountableIn M I)
    (h : Head M I F) (hi : M.mem i F) (b : M.obj)
    (g : Good M I K (erase M F i) w) :
    Typical M (single M i) fun t => ∃ y, Good M I K F (splice M F (erase M F i) w y) ∧
      degree (X M b y i) = degree (X M b t i) := by
  let E := erase M F i
  let D₀ := diff M I E
  have sub : M.sub (single M i) D₀ := by
    intro x hx; obtain rfl := single_mem.mp hx
    exact (diff_spec _ _ _ _).mpr ⟨h.1 _ hi,fun e => ((erase_spec _ _ _ _).mp e).2 rfl⟩
  have comp : Complement M D₀ (single M i) (diff M I F) := by
    intro x; unfold D₀ E
    rw [diff_spec,diff_spec,erase_spec,single_mem]
    exact ⟨fun ⟨u,v⟩ => ⟨⟨u,fun z => v z.1⟩,fun e => v (e ▸ hi)⟩,
      fun ⟨⟨u,v⟩,e⟩ => ⟨u,fun z => v ⟨z,e⟩⟩⟩
  let P := fun t => ∃ y, Good M I K F (splice M F E w y) ∧
    degree (X M b y i) = degree (X M b t i)
  have d : D (base M) P := by unfold P Good X IU222FO.row; pr224
  rcases m.zero_one (countable_sub c (J:=single M i) (fun x hx =>
    ((diff_spec _ _ _ _).mp (sub x hx)).1)) P d (by
      intro r t _ _ f
      have eq := flip_draw f b
      have j : M.mem i (single M i) := single_mem.mpr rfl
      have k := congrArg (fun x => read M x i) eq
      simp only [array_read (drawn _ _ _ _) j] at k
      unfold P; rw [k]) with a|a
  · exact a
  exfalso; apply g
  apply (section_iff m.sections (tail_count c E) sub comp
    (P:=fun z => ¬ M.mem (splice M I E w z) K) (by fc)).mpr
  apply Null.subset a
  intro t _ ht
  refine ⟨t,fun bad => ht ?_,rfl⟩
  apply bad.imp
  intro z _ hz
  have eq : splice M I E w (splice M D₀ (single M i) t z) =
      splice M I F (splice M F E w t) z := by
    apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
    intro j hj
    rw [splice_at hj,splice_at hj]
    by_cases l : M.mem j E
    · have o := ((erase_spec _ _ _ _).mp l).1
      rw [ite_eq_left l,ite_eq_left o,splice_at o,ite_eq_left l]
    rw [ite_eq_right l,splice_at ((diff_spec _ _ _ _).mpr ⟨hj,l⟩),single_mem]
    by_cases u : M.mem j F
    · have e : j = i := byContradiction fun v => l ((erase_spec _ _ _ _).mpr ⟨u,v⟩)
      rw [ite_eq_left e,ite_eq_left u,splice_at u,ite_eq_right l]
    rw [ite_eq_right u,ite_eq_right (show j ≠ i from fun e => u (e ▸ hi))]
  rwa [eq]

end Joined224
