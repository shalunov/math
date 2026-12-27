import OptCode824
import BridgeFamily824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU824Pick
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}

open IU8111DC IU8111DC.Packed
open Brief824.Degree
variable {G : M.obj} {r : Real M} {k : N M}

theorem start_code (h : Brief824.ZF M.toSets) (G : M.obj) (E : Real M) (k : N M) :
    ∃ q, Brief824.code M.toSets q ∧ ∀ a : Real M,
      event M.toSets q (binary a) ↔ start M G E k a := by
  obtain ⟨p,c,y⟩ := donor_open_event h (entry M G (nilW M)) 0
  obtain ⟨z,w,g⟩ := donor_open_event h E k
  obtain ⟨s,v,t⟩ := event_not h w
  obtain ⟨q,b,l⟩ := event_and h c v
  exact ⟨q,b,fun a => (l _ (bit_graph_real h a)).trans
    (and_congr (y a) ((t _ (bit_graph_real h a)).trans (not_congr (g a))))⟩

theorem trace_code (h : Brief824.ZF M.toSets) (G : M.obj) :
    ∃ f, Brief824.codedMap M.toSets f ∧
      ∀ (a : Real M) (r : Real M), hull G (nilW M) a →
      (∀ w, hull G w a → nextOpen r G w a) →
      M.app f (binary a) = binary (Project.answer (traceDigits G a)) := by
  obtain ⟨U,t⟩ := bit_opens G
  obtain ⟨p,c,d⟩ := donor_open_family h U
  obtain ⟨f,b⟩ := h.read_function c
  refine ⟨f,⟨b.1,p,b.2⟩,?_⟩
  intro a r m l
  apply h.bit_ext (Brief824.ZF.real_image b (bit_graph_real h a)) (bit_graph_real h _)
  intro i e
  let n : N M := ⟨i,e⟩
  rw [b.2.2 _ _ (bit_graph_real h a) e]
  refine (d a n).trans ((t n a).trans (((correct_near m l).2 n).trans ?_))
  change _ ↔ M.app (graphOf _) n.v = _
  rw [bit_graph_read h _ n]
  exact ⟨fun y => congrArg N.v y,fun y => N.ext y⟩

def chartTest (M : Model.{u}) (P : M.obj → M.obj → Prop) (a b : Real M) :=
  P (binary b) (binary a)

theorem select_off_open (h : Brief824.ZF M.toSets) (ac : SequenceChoice M)
    {P : M.obj → M.obj → Prop} {r : Real M}
    (d : IU8111DC.Reads r (fun p => chartTest M P (tape p.1.val) (tape p.2.val))) (k : N M) :
    ∃ q f V, Brief824.code M.toSets q ∧ Brief824.codedMap M.toSets f ∧ smallOpen M.toSets V k.v ∧
      ∀ x, Brief824.real M.toSets x →
        ((∃ y, Brief824.real M.toSets y ∧ P y x) → event M.toSets q x ∨ openCover M.toSets V x) ∧
        (event M.toSets q x → P (M.app f x) x) := by
  obtain ⟨G,E,b,v,w⟩ := envelopes ac r k
  obtain ⟨V,t,g⟩ := move_open_bound h b
  obtain ⟨q,c,s⟩ := start_code h G E k
  obtain ⟨f,m,e⟩ := trace_code h G
  refine ⟨q,f,V,c,m,t,?_⟩
  intro x rx
  let a := streamReal M x
  have xa : binary a = x := graph_streamReal (M:=M) h rx
  rw [← xa,s a]
  constructor
  · rintro ⟨y,ry,p⟩
    by_cases u : OpenAt E k a
    · exact .inr ((g a).mpr u)
    refine .inl ⟨v _ a ((Project.root_iff (P:=chartTest M P) d a).mpr ⟨streamReal M y,?_⟩),u⟩
    unfold chartTest binary
    rwa [graph_streamReal (M:=M) h ry]
  · rintro ⟨u,z⟩
    rw [e a r u (w a z)]
    exact Project.sound (P:=chartTest M P) d (traceIn G a) (correct_near u (w a z)).1
end IU824Pick
