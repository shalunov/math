import IU891Readback

/-! Internal suffix laws, with the original full tuple labels in their domain. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {w : Table M}

theorem truth (v : Valid w n) (h : k ≤ n) (a : At w k p) {P : Prop}
    (e : ∀ q, At w n q → (M.mem q B ↔ P)) : Holds w n B k p ↔ P := by
  apply skip v (refl n) (R:=fun _ => P) _ (fun q hq => (finish w n B q).trans (e _ hq))
    (fun _ _ _ _ _ _ _ => Iff.rfl) h a
  by_cases g : P
  · exact ((V.const M.empty).eq (V.const M.empty)).congr (fun _ => iff_of_true rfl g)
  · exact ((V.const M.empty).eq (V.const M.empty)).neg.congr
      (fun _ => iff_of_false (fun z => z rfl) g)

theorem conjunction (v : Valid w n) (h : k ≤ n) (a : At w k p)
    (e : ∀ q, At w n q → M.mem q B → M.mem q C → M.mem q E) :
    Holds w n B k p → Holds w n C k p → Holds w n E k p := by
  suffices t : ∀ q, At w k q → Holds w n B k q → Holds w n C k q → Holds w n E k q from t _ a
  apply backwards (r:=fun j => ∀ q, At w j q →
    Holds w n B j q → Holds w n C j q → Holds w n E j q) _ _ _ h
  · intro Γ A j u
    have d (L : M.obj) := holdsD w (Num.const n) (V.const L) u.up (V.last A)
    exact D.all ((atD _ u.up (V.last _)).imp ((d _).imp ((d _).imp (d _))))
  · intro q hq
    rw [finish,finish,finish]
    exact e _ hq
  intro j hj ih q hq
  rw [step w v hj hq,step w v hj hq,step w v hj hq]
  exact fun u z => (v _ hj).2.combine u z fun _ hx => ih _ (extend w hq (v _ hj).1 hx)

theorem alternative (v : Valid w n) (h : k ≤ n) (a : At w k p)
    (e : ∀ q, At w n q → M.mem q B ∨ M.mem q C) :
    Holds w n B k p ∨ Holds w n C k p := by
  suffices t : ∀ q, At w k q → Holds w n B k q ∨ Holds w n C k q from t _ a
  apply backwards (r:=fun j => ∀ q, At w j q → Holds w n B j q ∨ Holds w n C j q) _ _ _ h
  · intro Γ A j u
    have d (L : M.obj) := holdsD w (Num.const n) (V.const L) u.up (V.last A)
    exact D.all ((atD _ u.up (V.last _)).imp ((d _).or (d _)))
  · intro q hq
    rw [finish,finish]
    exact e _ hq
  intro j hj ih q hq
  rw [step w v hj hq,step w v hj hq]
  have d := holdsD w (Num.const n) (V.const B) (Num.const (S j))
    (snocV (Num.const j) (V.const q) (V.root M))
  rcases (v _ hj).2.decide d with u|u
  · exact .inl u
  exact .inr ((v _ hj).2.mono u fun _ hx g =>
    (ih _ (extend w hq (v _ hj).1 hx)).resolve_left g)

def suffix (w : Table M) (n k : N M) (p : M.obj) :=
  IU881.cut M (M.power (tuples w n)) (fun B => Holds w n B k p)

theorem suffixV {a b : Γ → N M} {f : Γ → M.obj}
    (w : Table M) (u : Num A a) (z : Num A b) (d : V A f) :
    V A (fun t => suffix w (a t) (b t) (f t)) :=
  vcut (vpow (tuplesV w u)) (holdsD w u.up (V.last _) z.up d.up)

theorem mem_suffix (w : Table M) (n k : N M) (p B : M.obj) :
    M.mem B (suffix w n k p) ↔ M.sub B (tuples w n) ∧ Holds w n B k p := by
  rw [suffix,mem_cut _ (holdsD _ (Num.const _) (V.root M) (Num.const _) (V.const _)),M.power_spec]

theorem suffix_ultra (v : Valid w n) (h : k ≤ n) (a : At w k p) :
    Ultra M (tuples w n) (suffix w n k p) := by
  obtain ⟨U,u,s⟩ := IU882.makeUltra (tuples w n) (fun B => Holds w n B k p)
    (holdsD w (Num.const n) (V.root M) (Num.const k) (V.const p))
    ((truth v h a (P:=True) fun _ hq => iff_of_true ((mem_tuples w _ _).mpr hq) trivial).mpr trivial)
    (fun e => (truth v h a (P:=False) (fun q _ => iff_of_false (M.empty_spec q) id)).mp e)
    (fun _ _ _ b c f => conjunction v h a (fun _ _ => f _) b c)
    (fun L => alternative v h a (fun q hq => (em (M.mem q L)).imp_right fun g =>
      (IU882.diff_spec _ _ _).mpr ⟨(mem_tuples w _ _).mpr hq,g⟩))
  have eq : suffix w n k p = U := by
    apply M.ext
    intro B
    rw [mem_suffix]
    exact ⟨fun g => (s B g.1).mpr g.2,fun g => ⟨u.sub g,(s B (u.sub g)).mp g⟩⟩
  rwa [eq]

def wordLaw (w : Table M) (n : N M) := suffix w n 0 M.empty

theorem wordUltra (v : Valid w n) : Ultra M (tuples w n) (wordLaw w n) :=
  suffix_ultra v (zle n) (empty_at w)

theorem event (v : Valid w n) (h : k ≤ n) (a : At w k p)
    {P : M.obj → Prop} (e : ∀ q, At w n q → (M.mem q B ↔ P q)) :
    Big M (suffix w n k p) P ↔ Holds w n B k p := by
  let L := IU881.cut M (tuples w n) (fun q => M.mem q B)
  have m (q) : M.mem q L ↔ At w n q ∧ M.mem q B := by
    rw [show L = _ from rfl,mem_cut _ ((V.root M).mem (V.const B)),mem_tuples]
  have s : M.sub L (tuples w n) := fun _ hx => (mem_tuples w _ _).mpr ((m _).mp hx).1
  have u := suffix_ultra v h a
  rw [big_congr (q:=fun q => M.mem q L) u (fun q hq => by
    have t := (mem_tuples w _ _).mp hq
    rw [m,and_iff_right t,e q t]),u.big_iff s,mem_suffix,and_iff_right s]
  apply compare_at v (refl n) _ h a
  intro q hq
  rw [finish,m,and_iff_right hq]

end IU891.Ordered
