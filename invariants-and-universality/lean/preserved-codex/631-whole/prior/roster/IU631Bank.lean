import IU631Covers
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {G κ B W : M.obj} {p m n l r s w : N M} {Z : Real M}

theorem cpMono {a b c d : N M} (e : a ≤ c) (f : b ≤ d) : cp a b ≤ cp c d :=
  ll (monoL _ (monoT (ll (monoL _ e) (monoR _ f)))) (monoR _ f)

theorem boolId (i : N M) : IU823FO.bool (IU823FO.bool i) = IU823FO.bool i := by
  unfold IU823FO.bool
  split <;> simp [nz]

theorem oneBound (x : Real M) (i : N M) : bit x i ≤ 1 := by
  unfold bit
  split
  · exact IU823FO.refl _
  · exact zle _

def largest (n : N M) := tab n (fun _ => (1 : N M))
theorem tabBound {f : Fn M} (hf : Inside f) (h : ∀ i, f i ≤ 1) (n : N M) :
    tab n f ≤ largest n := by
  apply cpMono (IU823FO.refl _)
  have c : Inside (fun _ : N M => (1 : N M)) := graph_exists (Num.const _)
  apply D.ind (r:=fun i => stack f i ≤ stack (fun _ => (1 : N M)) i) _ _ _ n
  · obtain ⟨_,rfl⟩ := hf.repr
    unfold stack
    wordsM
  · have e (g : Fn M) (hg : Inside g) : stack g 0 = 0 :=
      iter_zero _ (s:=fun i w => cp (g i) w) (fun i w => ((FnV.fixed hg).call i).cp w)
    rw [e _ hf,e _ c]
    exact IU823FO.refl _
  · intro k ih
    rw [stack_s hf,stack_s c]
    exact cpMono (h k) ih

def cell (r s i : N M) := IU823FO.bool (look (hi r) (cp s i))
def address (w s : N M) := cp (lo s) (IU823FO.bool (look w s))
def refines (cap r t : N M) :=
  lo r ≤ lo t ∧ ∀ s, s ≤ cap → ∀ i, i < lo r → cell t s i = cell r s i
def Distinct (p w cap : N M) :=
  (∀ s, Used p s → address w s ≤ cap) ∧
  ∀ s t, Used p s → Used p t → address w s = address w t → s = t
def interim (c old w r s i : N M) :=
  if i < c then IU823FO.bool (look old (cp s i)) else cell r (address w s) i

def Secure (M : Model.{u}) (G : M.obj) (c p j old w r : N M) :=
  ∀ x : Real M, (∀ s, Used p s → ∀ i, i < lo r →
    bit x (cp s i) = interim c old w r s i) → OpenAt M G p j x

theorem persist {c j old : N M} (d : Distinct p w n) (f : refines n r s)
    (h : Secure M G c p j old w r) : Secure M G c p j old w s := by
  intro x hx
  apply h
  intro a ha i hi
  rw [hx _ ha _ (tll hi f.1)]
  unfold interim
  rw [f.2 _ (d.1 _ ha) _ hi]

def inverse (p w a : N M) :=
  if a = address w (fst p) then fst p else
  if a = address w (snd p) then snd p else thd p

theorem invAt (d : Distinct p w n) (h : Used p s) :
    inverse p w (address w s) = s := by
  unfold inverse
  split
  next t => exact (d.2 _ _ h (.inl rfl) t).symm
  next t =>
    split
    next v => exact (d.2 _ _ h (.inr (.inl rfl)) v).symm
    next v => rcases h with rfl|rfl|rfl <;> first | rfl | contradiction

theorem interimInside (c old w r : N M) :
    Inside (fun k => interim c old w r (lo k) (hi k)) := by
  apply graph_exists
  unfold interim cell address
  wordsM

theorem interimRead (c old w r s i : N M) :
    bit (tape (fun k => interim c old w r (lo k) (hi k))) (cp s i) =
      interim c old w r s i := by
  rw [(interimInside _ _ _ _).bit_tape,lo_cp,hi_cp]
  unfold interim cell
  split <;> exact boolId _

theorem extendBank (joint : Joint M κ B W Z G) (c j old : N M)
    (d : Distinct p w n) (b : c ≤ lo r) :
    ∃ t, refines n r t ∧ Secure M G c p j old w t := by
  obtain ⟨T,st,eq,_⟩ := joint p
  let x := tape (fun k => interim c old w r (lo k) (hi k))
  obtain ⟨y,agr,hit⟩ := st.2 j x (lo r)
  obtain ⟨m,op⟩ := st.1 j y hit
  let u := cp (lo r) m
  let g := fun k => if hi k < lo r then cell r (lo k) (hi k)
    else bit y (cp (inverse p w (lo k)) (hi k))
  have gIn : Inside g := by
    apply graph_exists
    unfold g cell inverse address fst snd thd
    wordsM
  let t := cp u (tab (cp n u) g)
  have lt : lo t = u := lo_cp _ _
  have read (s i : N M) (hs : s ≤ n) (hi : i < u) : cell t s i =
      if i < lo r then cell r s i else bit y (cp (inverse p w s) i) := by
    unfold cell t
    rw [hi_cp,look_tab gIn (cpBound hs hi)]
    unfold g
    simp only [lo_cp,hi_cp]
    split
    · exact boolId _
    · exact bit_bool _ _
  have ref : refines n r t := by
    refine ⟨by rw [lt]; exact cpL _ _,?_⟩
    intro s hs i hi
    rw [read _ _ hs (tll hi (cpL _ _)),ite_eq_left hi]
  refine ⟨t,ref,?_⟩
  intro z hz
  apply (eq j z).mpr
  apply op
  intro s hs i hi
  have lu : i < u := tll hi (cpR _ _)
  apply (bitIff _ _ _).mp
  rw [hz _ hs _ (by rwa [lt])]
  rcases split_lt i (lo r) with e|e
  · have k := (bitIff _ _ _).mpr (agr s hs i e)
    unfold x at k
    rw [interimRead] at k
    unfold interim at k ⊢
    rw [ref.2 _ (d.1 s hs) _ e]
    exact k.symm
  · unfold interim
    rw [ite_eq_right (nlt (ll b e)),read _ _ (d.1 _ hs) lu,ite_eq_right (nlt e),invAt d hs]
end IU631FO
