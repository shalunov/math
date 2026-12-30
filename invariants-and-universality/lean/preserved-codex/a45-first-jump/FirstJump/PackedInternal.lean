import FirstJump.SimulationInternal

/-! Finite selectors and the packed positive event on the model's four tapes.
The entire enumeration uses one oracle and one numerical input. -/

open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.PackedInternal
universe u
variable {M : Model.{u}}
open Classical Computes FirstJump.SimulationInternal
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500

def code (k l d : N M) := cp k (cp l d)

def read (q : N M) (r : Real M) : N M :=
  look (hi (hi q)) (Cyl r (lo (hi q)))

def selected (q : N M) (r u : Real M) :=
  lo (read q r) = 1 ∧ InCyl u (Cyl (sample (hi (read q r))) (lo q))

def packed (f : Real M) (i a p c n q : N M) (r t s u : Real M) :=
  InCyl (join r t) p ∧ InCyl s c ∧ selected q r u ∧
    nested f i a n (join (join (join r t) s) u)

def exponent (p c j : N M) := plus (plus (lo (hi j)) (lo p)) (lo c)

theorem exponentPC (o : Fn M) (p c : N M) : Computes o (exponent p c) :=
  (ident.right.left.add (kon (lo p))).add (kon (lo c))

theorem read_code (k l d : N M) (r : Real M) :
    read (code k l d) r = look d (Cyl r l) := by
  simp only [read,code,lo_cp,hi_cp]

/-- Every internal assignment on the level can be stored in a single
finite table. The cylinder itself is the index in that table. -/
theorem tabulate {g : Fn M} (h : Inside g) (k l : N M) :
    ∃ d, ∀ r : Real M, read (code k l d) r = g (Cyl r l) := by
  refine ⟨tab (S (lastWord l)) g,fun r => ?_⟩
  rw [read_code]
  exact look_tab h (ltS.mpr (level_le l _ ⟨r,rfl⟩))

variable {r t s u f : Real M} {q p c v b : N M}

theorem selected_iff (q : N M) (r u : Real M) :
    selected q r u ↔ lo (read q r) = 1 ∧ Agree (sample (hi (read q r))) u (lo q) := by
  refine and_congr_right fun _ => ⟨agreeCyl,fun h => ?_⟩
  exact (own _ _).transfer (by rw [Cyl,lo_tab]; exact h)

private def Gate (p c q v b : N M) :=
  (∀ j, j < lo p → ev (ev j) < lo v ∧
    bit (sample v) (ev (ev j)) = IU823FO.bool (look p j)) ∧
  (∀ j, j < lo c → ev (S (ev j)) < lo v ∧
    bit (sample v) (ev (S (ev j))) = IU823FO.bool (look c j)) ∧
  (∀ j, j < lo (hi q) → ev (ev (ev j)) < lo v ∧
    bit (sample v) (ev (ev (ev j))) = bit (sample b) j) ∧
  lo (read q (sample b)) = 1 ∧
  ∀ j, j < lo q → S (ev j) < lo v ∧
    bit (sample v) (S (ev j)) = bit (sample (hi (read q (sample b)))) j

private theorem gatePC {o q v b : Fn M} (p c : N M) (hq : Computes o q) (hv : Computes o v)
    (hb : Computes o b) : Check o (fun i => Gate p c (q i) (v i) (b i)) := by
  have h := hv.ap ident.left
  have e := (ident (o:=o)).right.add ident.right
  have ee := e.add e
  have eo := e.succ.add e.succ
  have eee := ee.add ee
  have w : Computes o (fun i => Cyl (sample (b i)) (lo (hi (q i)))) :=
    Computes.tab (r:=fun i => bit (sample (b i))) hq.right.left
      (samplePC (hb.ap ident.left) ident.right)
  have d : Computes o (fun i => read (q i) (sample (b i))) := hq.right.right.look w
  unfold Gate
  apply Check.both
  · apply checkEvery _ (kon (lo p))
    exact (Check.lt ee h.left).both (Check.eq (samplePC h ee) ((kon p).look ident.right).bool)
  apply Check.both
  · apply checkEvery _ (kon (lo c))
    exact (Check.lt eo h.left).both (Check.eq (samplePC h eo) ((kon c).look ident.right).bool)
  apply Check.both
  · apply checkEvery _ hq.right.left
    exact (Check.lt eee h.left).both
      (Check.eq (samplePC h eee) (samplePC (hb.ap ident.left) ident.right))
  apply Check.both (Check.eq d.left (kon 1))
  apply checkEvery _ hq.left
  exact (Check.lt e.succ h.left).both
    (Check.eq (samplePC h e.succ) (samplePC (d.right.ap ident.left) ident.right))

private theorem ev_spec (x y : Real M) (j : N M) :
    bit (join x y) (ev j) = bit x j ∧ bit (join x y) (S (ev j)) = bit y j := join_spec x y j

private theorem gate_sound (g : Gate p c q v b) (h : InCyl (join (join (join r t) s) u) v) :
    InCyl (join r t) p ∧ InCyl s c ∧ selected q r u := by
  obtain ⟨a,d,l,o,m⟩ := g
  have e := (sample_mem v).same h
  have ar : Agree r (sample b) (lo (hi q)) := by
    intro j hj
    obtain ⟨k,z⟩ := l j hj
    rwa [e _ k,(ev_spec (join (join r t) s) u _).1,(ev_spec (join r t) s _).1,
      (ev_spec r t j).1] at z
  have y : read q r = read q (sample b) := by unfold read; rw [cyl_eq ar]
  refine ⟨?_,?_,(selected_iff _ _ _).mpr ?_⟩
  · intro j hj
    obtain ⟨k,z⟩ := a j hj
    rwa [e _ k,(ev_spec (join (join r t) s) u _).1,(ev_spec (join r t) s j).1] at z
  · intro j hj
    obtain ⟨k,z⟩ := d j hj
    rwa [e _ k,(ev_spec (join (join r t) s) u _).1,(ev_spec (join r t) s j).2] at z
  rw [y]
  refine ⟨o,fun j hj => ?_⟩
  obtain ⟨k,z⟩ := m j hj
  rw [e _ k,(ev_spec (join (join r t) s) u j).2] at z
  exact z.symm

private theorem even_lt {j n : N M} (a : j < n) : ev j < ev n :=
  IU823FO.trans (next _) (evlt a)

private theorem gate_complete (a : InCyl (join r t) p) (d : InCyl s c) (l : selected q r u)
    (w : N M) : ∃ v b, Gate p c q v b ∧ lo w ≤ lo v ∧ InCyl (join (join (join r t) s) u) v := by
  let m := plus (plus (plus (lo p) (lo c)) (plus (lo (hi q)) (lo q))) (lo w)
  let v := Cyl (join (join (join r t) s) u) (ev (ev (ev m)))
  let b := Cyl r (lo (hi q))
  have h : lo v = ev (ev (ev m)) := lo_tab _ _
  have e := agreeCyl (sample_mem v)
  have ar := agreeCyl (sample_mem b)
  have y : read q (sample b) = read q r := by unfold read; rw [← cyl_eq ar]
  obtain ⟨o,t'⟩ := (selected_iff _ _ _).mp l
  refine ⟨v,b,⟨?_,?_,?_,by rw [y]; exact o,?_⟩,?_,own _ _⟩
  · intro j hj
    have k : j < m := tll hj (ll (leP _ _) (ll (leP _ _) (leP _ _)))
    have z := even_lt (even_lt (tll k (leP m m)))
    rw [h,← e _ z,(ev_spec (join (join r t) s) u _).1,(ev_spec (join r t) s j).1]
    exact ⟨z,a j hj⟩
  · intro j hj
    have k : j < m := tll hj (ll (leQ _ _) (ll (leP _ _) (leP _ _)))
    have z := even_lt (evlt (tll k (leP m m)))
    rw [h,← e _ z,(ev_spec (join (join r t) s) u _).1,(ev_spec (join r t) s j).2]
    exact ⟨z,d j hj⟩
  · intro j hj
    have k : j < m := tll hj (ll (leP _ _) (ll (leQ _ _) (leP _ _)))
    have z := even_lt (even_lt (even_lt k))
    rw [h,← e _ z,(ev_spec (join (join r t) s) u _).1,(ev_spec (join r t) s _).1,
      (ev_spec r t j).1]
    exact ⟨z,ar j hj⟩
  · intro j hj
    have k : j < m := tll hj (ll (leQ _ _) (ll (leQ _ _) (leP _ _)))
    have z : S (ev j) < ev (ev (ev m)) := tll (evlt k) (ll (leP _ _) (leP _ _))
    rw [h,← e _ z,(ev_spec (join (join r t) s) u _).2,y]
    exact ⟨z,(t' j hj).symm⟩
  rw [h]
  exact ll (leQ _ _) (ll (leP _ _) (ll (leP _ _) (leP _ _)))

private def Accept (g : Fn M) (p c n q v b j : N M) :=
  let z := g (cp n j)
  Gate p c q v b ∧ z = cp 1 (hi z) ∧ lo (hi z) ≤ lo v ∧ InCyl (sample v) (hi z)

private def stream (g : Fn M) (p c i : N M) :=
  if Accept g p c (lo (lo i)) (hi (lo i)) (lo (hi i)) (lo (hi (hi i))) (hi (hi (hi i)))
    then cp 1 (lo (hi i)) else 0

private theorem streamPC {o g : Fn M} (hg : Computes o g) (p c : N M) :
    Computes o (stream g p c) := by
  have z := hg.ap (ident.left.left.pair ident.right.right.right)
  have e := (gatePC p c ident.left.right ident.right.left ident.right.right.left).both
    ((Check.eq z ((kon 1).pair z.right)).both
    ((Check.le z.right.left ident.right.left.left).both (inCylPC ident.right.left z.right)))
  exact e.choose ((kon 1).pair ident.right.left) (kon 0)

/-- Simultaneous enumeration in all selectors and all test levels. The
additional word v must contain the entire nested witness and every bit
needed by the selector and the two conditioning cylinders. -/
theorem packed_test (f : Real M) (i a p c : N M) :
    ∃ h W, Computes (bit f) h ∧ Enumerates h W ∧ ∀ n q r t s u,
      OpenAt W (cp n q) (join (join (join r t) s) u) ↔ packed f i a p c n q r t s u := by
  obtain ⟨g,V,hg,hV,eq⟩ := nested_test f i a
  have pc := streamPC hg p c
  obtain ⟨W,hW⟩ := represents pc.1
  refine ⟨_,W,pc,hW,fun n q r t s u => ⟨?_,?_⟩⟩
  · rintro ⟨v,m,k⟩
    obtain ⟨z,hz⟩ := (hW _ _).mp m
    simp only [stream,lo_cp,hi_cp] at hz
    split at hz
    · rename_i e
      obtain ⟨l,b,d,w⟩ := e
      rw [← (cp_inj hz).2] at k
      obtain ⟨hp,hc,sel⟩ := gate_sound l k
      exact ⟨hp,hc,sel,(eq n _).mp
        ⟨_,(hV _ _).mpr ⟨_,b⟩,w.transfer (((sample_mem _).same k).mono d)⟩⟩
    exact (tagged_ne _ hz).elim
  rintro ⟨hp,hc,sel,e⟩
  obtain ⟨w,m,l⟩ := (eq n _).mpr e
  obtain ⟨j,hj⟩ := (hV _ _).mp m
  obtain ⟨v,b,z,d,k⟩ := gate_complete hp hc sel w
  have valid : Accept g p c n q v b j := by
    simp only [Accept,hj,hi_cp]
    exact ⟨z,trivial,d,l.transfer ((k.same (sample_mem _)).mono d)⟩
  refine ⟨v,(hW _ _).mpr ⟨cp v (cp b j),?_⟩,k⟩
  simp only [stream,lo_cp,hi_cp,ite_eq_left valid]

end FirstJump.PackedInternal
