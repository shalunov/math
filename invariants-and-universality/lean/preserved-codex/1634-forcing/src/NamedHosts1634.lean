import GuestGraphs1634

/-! A universal decoder and the independent labels are themselves
function names. Every arbitrary graph name is an admissible guest on
each condition forcing it to be a function. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Finish
open EastonBV IU1634.Borel FaceRead
variable {B : Type} [CompleteBooleanAlgebra B] {m n : ℕ} {p : B}

def HostAt (p : B) (π : Fin n → Args B n → Args B m) (D : Name B) : Prop :=
  FunctionAt p n D ∧
  ∀ (G : Name B) (q : B), q ≤ p → FunctionAt q n G →
    ∃ L : Fin n → Name B, (∀ i, FunctionAt q m (L i)) ∧
      ∀ (x z : Args B n) (y : RealName B) (r : B), r ≤ q →
        (∀ i, r ≤ edge (L i) (π i x) (z i)) → r ≤ edge G x y → r ≤ edge D z y

def graphBits (n : ℕ) (D : Name B) : Prop :=
  ∀ k, ∃ T : Name B, Name.sub T (IU1633.Names.space B (Fin n)) = ⊤ ∧
    IU1633.Names.NamedFSigma (Fin n) T ∧
    ∀ (x : Args B n) (y : RealName B), edge D x y ≤ same (IU1633.Names.test T x) (y k)

theorem bit_graph {D : MapN B n} (hd : Local ⊤ D)
    (ht : ∀ k, ∃ T : Name B, Name.sub T (IU1633.Names.space B (Fin n)) = ⊤ ∧
      IU1633.Names.NamedFSigma (Fin n) T ∧ ∀ x : Args B n, IU1633.Names.test T x = D x k) :
    graphBits n (encode D) := by
  intro k
  obtain ⟨T,hs,hf,he⟩ := ht k
  refine ⟨T,hs,hf,fun x y => ?_⟩
  rw [he]
  exact (eq_rev ((value hd le_top).mp le_rfl)).trans (iInf_le _ k)

theorem host_of_maps (π : Fin n → Args B n → Args B m) {D : MapN B n}
    (hd : Local ⊤ D)
    (h : ∀ (A : MapN B n) (q : B), Local q A →
      ∃ f : Fin n → MapN B m, (∀ i, Local ⊤ (f i)) ∧
        ∀ x, q ≤ equal (D (fun i => f i (π i x))) (A x)) :
    HostAt ⊤ π (encode D) := by
  refine ⟨encoded hd,fun G q _ hg => ?_⟩
  obtain ⟨f,hf,hw⟩ := h _ q (decoded hg)
  refine ⟨fun i => encode (f i), fun i => encoded (p := q)
    (fun x y b _ he => hf i x y b le_top he), fun x z y r hr hz hy => ?_⟩
  apply (value hd le_top).mpr
  have he : r ≤ equal (D z) (D (fun i => f i (π i x))) :=
    hd _ _ _ le_top fun i => (value (hf i) le_top).mp (hz i)
  exact eq_rev (eq_trans he (eq_trans (hr.trans (hw x)) (read_edge hg hr hy)))

def omitOne (B : Type) (i : Fin 4) (x : Args B 4) : Args B 3 := i.removeNth x

theorem face_host {D : MapN B 4} (hd : universal4 D) :
    HostAt ⊤ (omitOne B) (encode D) :=
  host_of_maps _ hd.1 hd.2

def axisOne (B : Type) (i : Fin 2) (x : Args B 2) : Args B 1 := fun _ => x i

def both (F : Borel.Decoder B) : MapN B 2 := fun x => F (x 0) (x 1)

theorem loc_both {F : Borel.Decoder B} (h : lawful p F) : Local p (both F) :=
  fun _ _ _ hb he => h _ _ _ _ _ hb (he 0) (he 1)

omit [CompleteBooleanAlgebra B] in
theorem two (x : Args B 2) : ![x 0,x 1] = x := by
  funext i
  fin_cases i <;> rfl

theorem square_host {F : Borel.Decoder B} (hf : strongSquare F) :
    HostAt ⊤ (axisOne B) (encode (both F)) := by
  apply host_of_maps _ (loc_both hf.1)
  intro A q ha
  have he : lawful q (fun x y => A ![x,y]) := by
    intro x y u v b hb hx hy
    apply ha _ _ b hb
    intro i
    fin_cases i
    · exact hx
    · exact hy
  obtain ⟨f,g,hf',hg,hw⟩ := hf.2 _ q he
  let t (l : RealName B → RealName B) : MapN B 1 := fun z => l (z 0)
  refine ⟨![t f,t g],?_,fun x => ?_⟩
  · intro i
    fin_cases i
    · exact fun _ _ _ _ hx => (hx 0).trans (hf' _ _)
    · exact fun _ _ _ _ hx => (hx 0).trans (hg _ _)
  have h := hw (x 0) (x 1)
  rw [two] at h
  exact h

theorem square_bits {F : Borel.Decoder B} (hf : strongSquare F) (ht : namedBits F) :
    graphBits 2 (encode (both F)) := by
  apply bit_graph (loc_both hf.1)
  intro k
  obtain ⟨T,hs,hn,he⟩ := ht k
  refine ⟨T,hs,hn,fun x => ?_⟩
  have h := he (x 0) (x 1)
  rw [two] at h
  exact h

def asDecoder (D : Name B) : Borel.Decoder B := fun x y => decode 2 D ![x,y]

/-- The converse is local. Even a proposed universal graph that is
only typed and universal on p gives universality of its decoding on p. -/
theorem square_reflect {D : Name B} (hd : HostAt p (axisOne B) D) :
    p ≤ realUniversal (asDecoder D) := by
  refine le_inf ((lawful_iff _ _).mp ?_) (le_iInf fun A => le_himp_iff.mpr ?_)
  · intro x y u v b hb hx hy
    apply decoded hd.1 ![x,y] ![u,v] b hb
    intro i
    fin_cases i
    · exact hx
    · exact hy
  let q := p ⊓ respects A
  have ha : Local q (both A) := loc_both ((lawful_iff _ _).mpr inf_le_right)
  obtain ⟨L,hL,hw⟩ := hd.2 _ q inf_le_left (encoded ha)
  let f (i : Fin 2) (x : RealName B) := decode 1 (L i) (fun _ => x)
  have hf (i : Fin 2) : q ≤ unaryRespects (f i) :=
    le_iInf fun x => le_iInf fun y => le_himp_iff.mpr (decoded (hL i)
      (fun _ => x) (fun _ => y) _ inf_le_left (fun _ => inf_le_right))
  refine le_iSup_of_le (f 0) (le_iSup_of_le (f 1)
    (le_inf (le_inf (hf 0) (hf 1)) (le_iInf fun x => le_iInf fun y => ?_)))
  exact read_edge hd.1 (show q ≤ p from inf_le_left)
    (hw ![x,y] ![f 0 x,f 1 y] (A x y) q le_rfl (by
      intro i
      fin_cases i
      · exact decoded_at (hL 0) (fun _ => x)
      · exact decoded_at (hL 1) (fun _ => y)) (present (both A) ![x,y]))

end IU1634.Finish
