import IU873Words
/-! Finite dyadic costs. The injections and all their domains are internal. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def tags (E : Real M) (k : N M) :=
  cut M (cross M M.omega (M.power M.omega)) fun p =>
    ∃ n : N M, ∃ a : Real M, p = M.ordered n.v (seg a n) ∧ stage E k n a

theorem tag_spec (E : Real M) (k n : N M) (a : Real M) :
    hit M (tags E k) a.v n ↔ stage E k n a := by
  have d : D (base M) (fun p => ∃ j : N M, ∃ b : Real M,
      p = M.ordered j.v (seg b j) ∧ stage E k j b) := by
    apply D.exN; apply D.exR
    let j := (Num.norm (V.last (base M))).up
    let b := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (j.v.ord (segD b j))).and
      (stageD (RV.const E) (Num.const k) j b)
  unfold hit tags
  constructor
  · rintro ⟨s,t,v⟩
    obtain ⟨_,j,b,e,h⟩ := (mem_cut _ d _).mp t
    obtain ⟨u,g⟩ := op_inj (M:=M) e
    obtain rfl := N.ext u
    exact stageL _ _ _ _ _ (seg_iff.mp (g.symm.trans ((extends_iff _ _ _).mp v))) h
  · intro h
    refine ⟨seg a n,(mem_cut _ d _).mpr ⟨?_,n,a,rfl,h⟩,(extends_iff _ _ _).mpr rfl⟩
    exact in_cross n.ok ((M.power_spec _ _).mpr (fun x hx => nat_sub n _ (seg_sub _ _ x hx)))

theorem tag_seen (E : Real M) (k n : N M) (s : M.obj) :
    seen M (tags E k) s n → Hit E k n (Cyl (view M s) n) := by
  intro h
  have t := h
  rw [← seg_view h.1,seen_seg] at t
  obtain ⟨i,l,f⟩ := t
  exact ⟨_,rfl,stage_mono l _ ((tag_spec _ _ _ _).mp f)⟩

theorem charge_bound {E : Real M} {k : N M} (h : Bound E k) (m : N M) :
    charge E k (plus k m) ≤ pow m := by
  have u := (bound_iff _ _).mp h (plus k m)
  rw [show pow (plus k m) = stretch (pow m) k by
    unfold pow; rw [comm k m,stretch_assoc]] at u
  exact cancel_stretch u

theorem budget_tags {E : Real M} {k : N M} (h : Bound E k) : budget M (tags E k) k := by
  intro m
  let n := plus k m
  obtain ⟨f,p,q⟩ := (embeds_iff (hit_count E k n) (level_count m)).mpr (charge_bound h m)
  let g (s : M.obj) := seg (unword (val M f (Cyl (view M s) n))) m
  have d : V (base M) g := segD (unwordD (Num.val (V.const f)
    (cylD (RV.view (V.root M)) (Num.const n)))) (Num.const m)
  have e (s) (t : seen M (tags E k) s n) :
      read M (graphOn M (M.power n.v) g) s = g s :=
    rd_graph d ((M.power_spec _ _).mpr t.1)
  refine ⟨graphOn M (M.power n.v) g,fun s t => ?_,fun s t u v r => ?_⟩
  · rw [e _ t]; exact seg_sub _ _
  · rw [e _ u,e _ v] at r
    have a := tag_seen _ _ _ _ u
    have b := tag_seen _ _ _ _ v
    have c := q _ _ a b (seg_unword_inj (p _ a) (p _ b) r)
    exact (seg_view u.1).symm.trans ((seg_iff.mpr (cyl_same.mp c)).trans (seg_view v.1))

theorem thin_to_cover {P : Real M → Prop} {k : N M} (h : Thin P k) :
    ∃ O, budget M O k ∧ ∀ a, P a → ∃ n, hit M O a.v n := by
  obtain ⟨E,b,r⟩ := h
  refine ⟨tags E k,budget_tags b,fun a u => ?_⟩
  obtain ⟨n,t⟩ := (covered E a k).mp (r a u)
  exact ⟨n,(tag_spec _ _ _ _).mpr t⟩

def test (O : M.obj) (n : N M) (a : Real M) :=
  ∃ j, j ≤ n ∧ hit M O a.v j

theorem testD (O : M.obj) (h : Num A i) (r : RV A x) :
    D A fun t => test O (i t) (x t) := by
  apply D.exN
  let j := Num.norm (V.last A)
  exact (j.le h.up).and (IU881.hitD (V.const _) r.up.v j)

theorem testL (O : M.obj) (n : N M) : Local n (test O n) :=
  fun _ _ d ⟨j,l,h⟩ => ⟨j,l,hit_mono l d h⟩

theorem testR (O : M.obj) (n : N M) : Region M (test O n) :=
  fun r => testD _ (Num.const _) r

theorem test_cost {O : M.obj} {k : N M} (b : budget M O k) (m : N M) :
    size (test O (plus k m)) (plus k m) ≤ pow m := by
  let n := plus k m
  obtain ⟨f,g,h⟩ := b m
  let p (w : N M) := seg (unword w) n
  have d (w) (t : slice (test O n) n w) : seen M O (p w) n := by
    obtain ⟨a,rfl,r⟩ := t
    exact (seen_seg _ _ _).mpr (testL _ _ _ _ (agreeCyl (unword_cyl _)) r)
  let r (w : N M) := Cyl (view M (read M f (p w))) m
  have e : Inside r := graph_exists (cylD (RV.view ((V.const f).rd
    (segD (unwordD (Num.norm (V.root M))) (Num.const n)))) (Num.const m))
  apply (size_card (testR O n) n).le (level_count m) e (fun _ _ => ⟨_,rfl⟩)
  intro w v a c u
  have eq := seg_iff.mpr (cyl_same.mp u)
  rw [seg_view (g _ (d _ a)),seg_view (g _ (d _ c))] at eq
  have l : ∀ w, slice (test O n) n w → Level n w := fun _ ⟨z,o,_⟩ => ⟨z,o⟩
  exact seg_unword_inj (l _ a) (l _ c) (h _ _ (d _ a) (d _ c) eq)

end IU873
