import RR.ModelRows
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- Internal compactness of an increasing cover by prefix conditions. -/
theorem bounded_stage {P : N M → Real M → Prop} (d : ChoiceDef M P)
    (l : ∀ n, Local n (P n)) (u : ∀ m n, m ≤ n → ∀ x, P m x → P n x)
    (h : ∀ x, ∃ n, P n x) : ∃ n, ∀ x, P n x := by
  let z := Num.norm (V.root M)
  obtain ⟨U,e⟩ := mark_set (M:=M) (fun _ _ => (0:N M) = 0)
    ((Num.const _).eq (Num.const _))
  obtain ⟨V,r⟩ := mark_set (fun _ w => P (lo w) (sample w)) (d z.hi.lo (sampleD z.hi))
  have c (a) : stage U 0 0 a := ⟨Cyl a 0,by rw [Cyl,lo_tab]; exact refl _,(e _ _).mpr rfl,own _ _⟩
  have o (a) : OpenAt V 0 a := by
    obtain ⟨m,p⟩ := h a
    refine ⟨_,(r _ _).mpr ?_,own a m⟩
    rw [Cyl,lo_tab]
    exact l m _ _ (agreeCyl (sample_mem _)) p
  obtain ⟨n,q⟩ := IU8111.finite_cover (U:=U) (V:=V) (m:=0) (fun a _ => o a)
  refine ⟨n,fun a => ?_⟩
  obtain ⟨w,b,t,v⟩ := q a (c a)
  exact u _ _ b a (l _ _ _ ((sample_mem w).same v) ((r _ _).mp t))

def Locate (U C : Real M) (i n : N M) :=
  ∀ a, ¬OpenAt U 0 a → ∃ e, stage C (cp i e) n a

theorem locateD (U C : Real M) : SeqDef M (Locate U C) := by
  intro Γ A x y i n
  apply allR
  let a := RV.view (V.last A)
  apply D.imp (openR _ _ a).neg
  apply D.exN
  exact stageD (RV.const C) (i.up.up.cp (Num.norm (V.last _))) n.up.up a.up

theorem locate {U C : Real M} (h : ∀ a, ¬OpenAt U 0 a → ∃ e, OpenAt C (cp i e) a) :
    ∃ n, Locate U C i n := by
  let P := fun n a => stage U 0 n a ∨ ∃ e, stage C (cp i e) n a
  have d : ChoiceDef M P := by
    intro Γ A x y n a
    apply D.or (stageD (RV.const _) (Num.const _) n a)
    apply D.exN
    exact stageD (RV.const C) ((Num.const _).cp (Num.norm (V.last _))) n.up a.up
  have l (n) : Local n (P n) := by
    rintro a b r (u|⟨e,v⟩)
    · exact .inl (stageL _ _ _ _ _ r u)
    exact .inr ⟨e,stageL _ _ _ _ _ r v⟩
  have u (m n) (r : m ≤ n) (a) : P m a → P n a := by
    rintro (v|⟨e,t⟩)
    · exact .inl (stage_mono r _ v)
    exact .inr ⟨e,stage_mono r _ t⟩
  have c (a) : ∃ n, P n a := by
    by_cases b : OpenAt U 0 a
    · obtain ⟨m,g⟩ := (covered _ _ _).mp b
      exact ⟨m,.inl g⟩
    obtain ⟨e,t⟩ := h a b
    obtain ⟨m,g⟩ := (covered _ _ _).mp t
    exact ⟨m,.inr ⟨e,g⟩⟩
  obtain ⟨n,b⟩ := bounded_stage d l u c
  exact ⟨n,fun a q => (b a).resolve_left (fun v => q (stage_open _ v))⟩

theorem locate_all {U C : Real M} (n : N M)
    (h : ∀ i, i < n → ∀ a, ¬OpenAt U 0 a → ∃ e, OpenAt C (cp i e) a) :
    ∃ m, ∀ i, i < n → Locate U C i m := by
  let f := fun i => minim (Locate U C i)
  have d : SeqDef M (Locate U C) := locateD U C
  have t : Inside f := graph_exists (minD (P:=fun x => Locate U C (asN M x))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨m,w⟩ := finite_bound t n
  refine ⟨m,fun i j a b => ?_⟩
  obtain ⟨e,v⟩ := (min_spec (SeqDef.row d i) (locate (h i j))).1 a b
  exact ⟨e,stage_mono (w i j) _ v⟩

end RR.Internal
