import IU883LeastGraph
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

variable {H : M.obj} {U V' : Real M → Real M}

/-- An actual graph from the reals into ordered pairs of reals. Single
internal real codes give the graph, each bit family, and the inverse images
of the whole rectangular basis. Every internal sequence of open sets has
a single code for its inverse images as well. -/
def BorelLabel (M : Model.{u}) (H : M.obj) (U V' : Real M → Real M) :=
  PairGraph M H U V' ∧
  (∃ a b g r : Real M, Code a (fun i x => M.mem i.v (U x).v) ∧
    Code b (fun i x => M.mem i.v (V' x).v) ∧ Code g (PackedGraph M H) ∧
    Code r (fun i x => Cylinder (lo i) (U x) ∧ Cylinder (hi i) (V' x))) ∧
  ∀ O : Real M, ∃ c, Code c (OpenPre U V' O)

theorem borel_label (e : PairGraph M H U V') (h : BitCode U) (k : BitCode V') :
    BorelLabel M H U V' := by
  have r := rectangles h k
  have g : Borel (PackedGraph M H) := graph_borel e h k
  refine ⟨e,?_,open_code r⟩
  unfold BitCode at h k
  unfold Rectangles at r
  obtain ⟨a,a'⟩ := h.pack
  obtain ⟨b,b'⟩ := k.pack
  obtain ⟨c,c'⟩ := g.pack
  obtain ⟨d,d'⟩ := r.pack
  exact ⟨a,b,c,d,a',b',c',d'⟩

/-- Witnesses for the construction in the proof of the printed corollary. -/
def Construction (U V' : Real M → Real M) :=
  ∃ (T G L R : M.obj) (g l u v : Real M), Carrier M G L R g l ∧ Causal.Exact M T ∧
    degree u ≠ degree v ∧ SearchCodes L R ∧ Rule L R u v U V' ∧
    ∀ x y : Real M, degree x ≠ degree y →
      Unordered (U (testPoint G T x y)) (V' (testPoint G T x y)) x y

/-- Invariants and Universality, Corollary 8.8.3, inv:c:label.
All sets, reals, programs, degrees and arbitrary selectors live in M. -/
theorem global_labeling_of_a_pair_8_8_3 (M : Model.{u}) (ad : AD M) :
    ∃ (H : M.obj) (U V : Real M → Real M),
      BorelLabel M H U V ∧
      (∀ w, degree (U w) ≠ degree (V w)) ∧
      (∀ w z, degree w = degree z → Unordered (U w) (V w) (U z) (V z)) ∧
      NoSelector U V ∧ Construction U V := by
  obtain ⟨_,T,F,D₀,D₁,I,c,d,e,t,G,L,R,g,l,k,_,_,_,dock,miss⟩ :=
    Causal.prefix_transducer_and_docking M ad
  obtain ⟨a',_,_,d',e',_⟩ := t
  have lc := k.2.1
  have rc := k.2.2.2.2.2.2.1
  have b := candidate_borel lc rc d' e'
  let u := IU882.blank M
  obtain ⟨v,n'⟩ := IU882.escape u
  have ne : degree u ≠ degree v := fun j => n' ((degree_eq _ _).mp j).2
  obtain ⟨H,f,p',q'⟩ := label_graph b (left_chart lc d') (right_chart lc e') u v
  exact ⟨H,_,_,borel_label f p' q',distinct b ne,fun _ _ => invariant k b u v,
    no_selector k dock b u v miss,
    T,G,L,R,g,l,u,v,k,a',ne,search_codes b,exact_rule b u v,
    fun _ _ => on_marked k dock b u v⟩

end IU883.Global
