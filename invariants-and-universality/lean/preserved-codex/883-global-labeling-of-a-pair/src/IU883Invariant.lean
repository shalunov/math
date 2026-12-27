import IU883GraphCode
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {T L R D₀ D₁ : M.obj} {c d e u v : Real M}

def Unordered (x y u v : Real M) :=
  (degree x = degree u ∧ degree y = degree v) ∨
  (degree x = degree v ∧ degree y = degree u)

theorem read_range (h : Carrier M G L R c d) (e' : M.mem x.v R) :
    actOn G (actOn L x) = x := by
  obtain ⟨_,_,_,_,inv,im,_⟩ := h
  obtain ⟨y,t'⟩ := (im _).mp e'
  unfold actOn
  rw [t',inv,view_eq,← t',view_eq]

/-- Two equivalent points anywhere in the compact range have the same
unordered output degrees. This includes inputs outside the encoder image. -/
theorem compare_range (h : Carrier M G L R c d) (a' : M.mem x.v R) (b' : M.mem y.v R)
    (t' : degree x = degree y) :
    Unordered (leftRow L x) (rightRow L x) (leftRow L y) (rightRow L y) := by
  have r : E0 (actOn L x) (actOn L y) := by
    apply (h.2.2.2.1 _ _).mpr
    change degree (actOn G (actOn L x)) = degree (actOn G (actOn L y))
    rwa [read_range h a',read_range h b']
  rcases inverse_tail r with ⟨p',q'⟩|⟨p',q'⟩
  · exact .inl ⟨finite_degree p',finite_degree q'⟩
  · exact .inr ⟨finite_degree p',finite_degree q'⟩

theorem any_witness (h : Carrier M G L R c d) (b' : Borel (Candidate L R))
    (u v : Real M) (a' : Valid L R x y) :
    Unordered (leftLabel L R u x) (rightLabel L R v x) (leftRow L y) (rightRow L y) := by
  have s' := valid_success a'
  have r := (index_first b' s').1.2
  unfold leftLabel rightLabel chooseRow
  rw [ite_eq_left s',ite_eq_left s']
  exact compare_range h r.1 a'.1 (r.2.1.trans a'.2.1.symm)

theorem invariant (h : Carrier M G L R c d) (b' : Borel (Candidate L R))
    (u v : Real M) (a' : degree x = degree y) :
    Unordered (leftLabel L R u x) (rightLabel L R v x)
      (leftLabel L R u y) (rightLabel L R v y) := by
  by_cases q : success (Candidate L R) y
  · have t' := any_witness h b' u v (valid_move (index_first b' q).1.2 a'.symm)
    unfold leftLabel rightLabel chooseRow at *
    rwa [ite_eq_left q,ite_eq_left q]
  · have e' : ¬ success (Candidate L R) x := fun t => q (success_move t a')
    unfold leftLabel rightLabel chooseRow
    rw [ite_eq_right e',ite_eq_right e',ite_eq_right q,ite_eq_right q]
    exact .inl ⟨rfl,rfl⟩

theorem distinct (b' : Borel (Candidate L R)) (a' : degree u ≠ degree v) (x : Real M) :
    degree (leftLabel L R u x) ≠ degree (rightLabel L R v x) := by
  unfold leftLabel rightLabel chooseRow
  by_cases s' : success (Candidate L R) x
  · rw [ite_eq_left s',ite_eq_left s']
    exact (index_first b' s').1.2.2.2
  · rwa [ite_eq_right s',ite_eq_right s']

theorem marked (k : Causal.Dock M T F D₀ D₁ G L R)
    (a' : degree x ≠ degree y) :
    let w := testPoint G T x y
    Valid L R w w ∧
    ((leftRow L w = x ∧ rightRow L w = y) ∨ (leftRow L w = y ∧ rightRow L w = x)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,t',_⟩ := k
  obtain ⟨_,r,e',_⟩ := t' x y
  let w := testPoint G T x y
  have l : actOn L w = Causal.encode x y := by rw [actOn,e',view_eq]
  have o : (leftRow L w = x ∧ rightRow L w = y) ∨
      (leftRow L w = y ∧ rightRow L w = x) := by
    unfold leftRow rightRow; rw [l]; exact (Causal.on_image _ _).1
  refine ⟨⟨r,rfl,?_⟩,o⟩
  change degree (leftRow L w) ≠ degree (rightRow L w)
  rcases o with ⟨p',q'⟩|⟨p',q'⟩
  · rwa [p',q']
  · rw [p',q']; exact Ne.symm a'

theorem on_marked (h : Carrier M G L R c d) (k : Causal.Dock M T F D₀ D₁ G L R)
    (b' : Borel (Candidate L R)) (u v : Real M) (a' : degree x ≠ degree y) :
    let w := testPoint G T x y
    Unordered (leftLabel L R u w) (rightLabel L R v w) x y := by
  obtain ⟨m',o⟩ := marked k a'
  have t' := any_witness h b' u v m'
  rcases o with ⟨p',q'⟩|⟨p',q'⟩
  · rwa [p',q'] at t'
  · rw [p',q'] at t'
    exact Or.symm t'

def NoSelector (U V' : Real M → Real M) :=
  ∀ S : M.obj, (∀ w z : Real M, degree w = degree z → read M S w.v = read M S z.v) →
    ∃ w : Real M, read M S w.v ≠ degree (U w) ∧ read M S w.v ≠ degree (V' w)

theorem no_selector (h : Carrier M G L R c d) (k : Causal.Dock M T F D₀ D₁ G L R)
    (b' : Borel (Candidate L R)) (u v : Real M) (n' : Causal.Misses M T G R) :
    NoSelector (leftLabel L R u) (rightLabel L R v) := by
  intro S e'
  obtain ⟨x,y,t',_,p',q'⟩ := n' S e'
  refine ⟨testPoint G T x y,?_⟩
  rcases on_marked h k b' u v t' with ⟨i',j'⟩|⟨i',j'⟩
  · rw [i',j']; exact ⟨p',q'⟩
  · rw [i',j']; exact ⟨q',p'⟩

end IU883.Global
