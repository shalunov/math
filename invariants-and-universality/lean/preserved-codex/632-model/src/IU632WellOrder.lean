import IU632High
import IU632Full
import IU632Rank
import IU632NoEnumeration

/-! A set of reals whose E₀ classes carry distinct ordinal labels
admits no internal injection from the entire Cantor space under AD. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU16410 IU823FO IU823FO.TraceP Classical
noncomputable section
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

theorem no_perfect {U κ g : M.obj} (ad : AD M) (hk : M.Ordinal κ)
    (hu : sub M.mem U (cantor M))
    (a : ∀ x : Real M, M.mem x.v U → M.mem (read M g (cls x)) κ)
    (b : ∀ x y : Real M, M.mem x.v U → M.mem y.v U →
      read M g (cls x) = read M g (cls y) → cls x = cls y) :
    ¬ Embeds M (cantor M) U := by
  rintro ⟨f,hf,inj⟩
  let F := fun x => view M (read M f x)
  have typed (x) (hx : M.mem x (cantor M)) : M.mem (F x).v U ∧ (F x).v = read M f x := by
    obtain ⟨y,⟨hy,hyf⟩,_⟩ := hf.2 x hx
    have eq : (view M y).v = y :=
      congrArg Real.v (view_eq (M:=M) ⟨y,(M.power_spec _ _).mp (hu y hy)⟩)
    unfold F
    rw [read_spec hf hyf,eq]
    exact ⟨hy,rfl⟩
  -- Minimize over the whole source class without choosing representatives.
  let P := fun q z => ∃ x, M.mem x (cantor M) ∧ q = cls (view M x) ∧ z = read M g (cls (F x))
  let L := fun q z => M.mem z κ ∧ P q z ∧ ∀ y, M.mem y z → ¬ P q y
  let m := fun q => pick M.empty (L q)
  have vm {Γ : Type u} {A : Ctx M Γ} {q : Γ → M.obj} (d : V A q) : V A (fun t => m (q t)) := by
    apply V.pick (r:=fun t => L (q t)) (V.const _)
    unfold L P F
    repeat' first | with_reducible apply v_cls | fo5
    · exact d.up.up
    · exact d.up.up.up
  have minimum (q) (hq : M.mem q (quot M)) : M.mem (m q) κ ∧ P q (m q) := by
    obtain ⟨s,hs⟩ := sep (M:=M) κ (p:=P q) (by
      unfold P F
      repeat' first | with_reducible apply v_cls | fo5)
    obtain ⟨x,hx⟩ := (mem_quot M q).mp hq
    have hx' : M.mem x.v (cantor M) := (M.power_spec _ _).mpr x.sub
    have hsx : M.mem (read M g (cls (F x.v))) s :=
      (hs _).mpr ⟨a _ (typed _ hx').1,x.v,hx',by rwa [view_eq],rfl⟩
    obtain ⟨z,hz,hmin⟩ := M.foundation s (fun e => M.empty_spec _ (e ▸ hsx))
    obtain ⟨hzk,hp⟩ := (hs _).mp hz
    have hL : L q z := ⟨hzk,hp,fun y hy py => hmin y hy
      ((hs _).mpr ⟨hk.1 z hzk y hy,py⟩)⟩
    have eq : m q = z := by
      apply pick_spec hL
      intro y hy
      rcases hk.2.2 y z hy.1 hzk with r|r|r
      · exact r
      · exact (hL.2.2 _ r hy.2.1).elim
      · exact (hy.2.2 _ r hp).elim
    rw [eq]
    exact ⟨hzk,hp⟩
  have h : RowTest M (fun x _ y _ => M.mem (m x) (m y)) := by
    intro Γ A x v y w hx _ hy _
    exact (vm hx).mem (vm hy)
  obtain ⟨R,u,v,hR,huq,_,swap⟩ := row_swap (T:=fun x _ y _ => M.mem (m x) (m y)) ad @h
  obtain ⟨hum,x,hx,_,he⟩ := minimum u huq
  obtain ⟨enum,cover⟩ := enum_class (F x)
  -- Read the inverse of f only at values in its image.
  let I := fun i z => M.mem z (cantor M) ∧ read M f z = read M enum i
  let inv := fun i => pick M.empty (I i)
  have d : V (base M) inv := by
    apply V.pick (r:=I) (V.const _)
    unfold I
    fo
  obtain ⟨r,hr,heval⟩ := graph_exists_on (M:=M) M.omega (B:=fun _ => True)
    (v_cls (RV.view d)) (fun _ _ => trivial)
  apply no_enumeration (h:=r) hR
  intro q hq
  obtain ⟨hmq,y,hy,eq,ey⟩ := minimum q (hR.1 q hq)
  obtain ⟨p,hp,ne⟩ := full_other hR q
  have sw := swap q p hq hp ne
  have same : m u = m q := by
    rcases hk.2.2 _ _ hum hmq with e|e|e
    · exact e
    · exact (no_cycle e (sw.mpr e)).elim
    · exact (no_cycle e (sw.mp e)).elim
  have fixed := b (F x) (F y) (typed _ hx).1 (typed _ hy).1 (he.symm.trans (same.trans ey))
  obtain ⟨i,hi,ei⟩ := cover _ ((cls_eq _ _).mp fixed)
  have ih : I i y := ⟨hy,(typed _ hy).2.symm.trans ei.symm⟩
  have e : inv i = y := pick_spec ih (fun z hz => inj z y hz.1 hy (hz.2.trans ih.2.symm))
  refine ⟨i,hi,?_⟩
  rw [read_spec hr (heval _ hi),e,eq]

end
end InvariantsUniversality.Chapter6.InternalJ
