import IU881Names
/-! A witnessed disagreement tests one possible index in the
equivalence class of the first degree. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO
variable {x y U C : Real M}

def separated (U C : Real M) (n : N M) (x y : Real M) :=
  OpenAt U 0 x ∨ OpenAt U 0 y ∨
    ∃ j k l, k ≠ l ∧ OpenAt C (cp n (cp j k)) x ∧ OpenAt C (cp 0 (cp j l)) y

theorem separatedD (U C : Real M) (d : Num A i) (v : RV A r) (w : RV A s) :
    D A (fun t => separated U C (i t) (r t) (s t)) := by
  apply D.or (openR _ _ v); apply D.or (openR _ _ w)
  apply D.exN; apply D.exN; apply D.exN
  have j := (Num.norm (V.last A)).up.up
  have k := (Num.norm (V.last A.up)).up
  have l := Num.norm (V.last A.up.up)
  exact (k.eq l).neg.and ((openD (RV.const _) (d.up.up.up.cp (j.cp k)) v.up.up.up).and
    (openD (RV.const _) ((Num.const _).cp (j.cp l)) w.up.up.up))

theorem sep_diff (h : charts a H U C)
    (e : value M M.omega a H x ≠ value M M.omega a H y) (n : N M) :
    separated U C n x y := by
  by_cases u : OpenAt U 0 x
  · exact .inl u
  by_cases v : OpenAt U 0 y
  · exact .inr (.inl v)
  obtain ⟨p,r,t⟩ := h _ u
  obtain ⟨q,s,w⟩ := h _ v
  right; right
  apply Classical.byContradiction; intro no
  have z : representative p n = representative q 0 := by
    apply Real.by_bit; intro j
    exact Classical.byContradiction fun f => no ⟨j,_,_,f,(t _ _ _).mpr rfl,(w _ _ _).mpr rfl⟩
  apply e
  rw [r,s,← rep_degree p n,z,rep_degree]

theorem sep_blocked (h : charts a H U C)
    (e : value M M.omega a H x = value M M.omega a H y)
    (b : ∀ n, separated U C n x y) : OpenAt U 0 x ∨ OpenAt U 0 y := by
  apply Classical.byContradiction; intro no
  obtain ⟨p,r,t⟩ := h x (fun a => no (.inl a))
  obtain ⟨q,s,w⟩ := h y (fun a => no (.inr a))
  obtain ⟨n,a⟩ := rep_complete (x:=p) (y:=representative q 0)
    (by rw [rep_degree,← r,← s,e])
  rcases b n with g|g|⟨j,k,l,d,u,v⟩
  · exact no (.inl g)
  · exact no (.inr g)
  apply d; rw [← (t _ _ _).mp u,← (w _ _ _).mp v,a]

theorem sep_local {n : N M} (h : separated U C n x y) :
    ∃ m, ∀ x' y', Agree x x' m → Agree y y' m → separated U C n x' y' := by
  rcases h with e|e|⟨j,k,l,u,v,w⟩
  · obtain ⟨m,d⟩ := openO _ _ _ e
    exact ⟨m,fun _ _ a _ => .inl (d _ a)⟩
  · obtain ⟨m,d⟩ := openO _ _ _ e
    exact ⟨m,fun _ _ _ a => .inr (.inl (d _ a))⟩
  obtain ⟨r,d⟩ := openO _ _ _ v
  obtain ⟨s,b⟩ := openO _ _ _ w
  exact ⟨plus r s,fun _ _ a c => .inr (.inr ⟨j,k,l,u,d _ (a.mono (leP _ _)),
    b _ (c.mono (leQ _ _))⟩)⟩

end IU881.Freeze
