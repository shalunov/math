import CohenInternal.Native
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

theorem two_neg (h : Test P) : Two (fun i x => ¬P i x) := by
  refine ⟨fun t => P (lo t),h.pre ident.left,?_⟩
  intro i x
  simp only [lo_cp]
  exact ⟨fun u => ⟨0,u⟩,fun ⟨_,u⟩ => u⟩

def Conflict (p : Op M) (i : N M) (x : Real M) :=
  ¬ p.live i ∨ ∃ j, j < lo (p.need i) ∧
    ∃ v, v ≠ hi (look (p.need i) j) ∧ bit x (cp (lo (look (p.need i) j)) v) = 1

theorem conflict_test (p : Op M) : Test (Conflict p) := by
  have u := (p.asks.ap ident.left).look ident.right
  apply (test_check p.test.neg).either
  apply Test.ex (F:=fun i j x => j < lo (p.need i) ∧
    ∃ v, v ≠ hi (look (p.need i) j) ∧ bit x (cp (lo (look (p.need i) j)) v) = 1)
  apply (test_check (Check.lt ident.right (p.asks.ap ident.left).left)).both
  apply Test.ex (F:=fun i v x => v ≠ hi (look (p.need (lo i)) (hi i)) ∧
    bit x (cp (lo (look (p.need (lo i)) (hi i))) v) = 1)
  exact (test_check (Check.eq ident.right (u.right.ap ident.left)).neg).both
    (test_bit ((u.left.ap ident.left).pair ident.right))

theorem two_pos (h : Test P) : Two P := by
  obtain ⟨p,g⟩ := h
  refine ⟨_,conflict_test p,?_⟩
  intro i x
  rw [g]
  apply exists_congr
  intro j
  constructor
  · rintro ⟨u,v⟩ (m|⟨k,l,y,a,b⟩)
    · exact m u
    exact a (((graph_pair _ _ _).mp b).symm.trans ((graph_spec _ _).mp (v k l)))
  intro z
  refine ⟨byContradiction fun u => z (.inl u),fun k l => (graph_spec _ _).mpr ?_⟩
  exact byContradiction fun u => z (.inr ⟨k,l,_,u,(graph_pair _ _ _).mpr rfl⟩)

theorem Two.congr (u : Two P) (e : ∀ i x, P i x ↔ Q i x) : Two Q := by
  obtain ⟨T,p,v⟩ := u
  exact ⟨_,p,fun i x => (e i _).symm.trans (v i x)⟩

theorem Two.pre (u : Two P) (v : Computes (Null M) a) : Two (fun i => P (a i)) := by
  obtain ⟨T,p,w⟩ := u
  refine ⟨_,p.pre ((v.ap ident.left).pair ident.right),fun i x => ?_⟩
  simp only [lo_cp,hi_cp,w]

theorem Two.both (u : Two P) (v : Two Q) : Two (fun i x => P i x ∧ Q i x) := by
  obtain ⟨T,p,w⟩ := u
  obtain ⟨F,q,b⟩ := v
  refine ⟨_,(p.pre (ident.left.pair ident.right.left)).either
    (q.pre (ident.left.pair ident.right.right)),fun i x => ?_⟩
  simp only [lo_cp,hi_cp,w,b,not_or]
  exact ⟨fun ⟨⟨j,h⟩,k,g⟩ => ⟨cp j k,by simp only [lo_cp,hi_cp];exact ⟨h,g⟩⟩,
    fun ⟨_,h,g⟩ => ⟨⟨_,h⟩,_,g⟩⟩

theorem Two.either (u : Two P) (v : Two Q) : Two (fun i x => P i x ∨ Q i x) := by
  obtain ⟨T,p,w⟩ := u
  obtain ⟨F,q,b⟩ := v
  refine ⟨_,p.both q,fun i x => ?_⟩
  simp only [w,b]
  constructor
  · rintro (⟨j,h⟩|⟨j,h⟩)
    · exact ⟨j,fun k => h k.1⟩
    exact ⟨j,fun k => h k.2⟩
  rintro ⟨j,h⟩
  by_cases e : T (cp i j) (graph x)
  · exact .inr ⟨j,fun k => h ⟨e,k⟩⟩
  exact .inl ⟨j,e⟩

theorem Two.ex {F : N M → N M → Real M → Prop} (u : Two (fun i => F (lo i) (hi i))) :
    Two (fun i x => ∃ j, F i j x) := by
  obtain ⟨T,p,w⟩ := u
  refine ⟨_,p.pre ((ident.left.pair ident.right.left).pair ident.right.right),fun i x => ?_⟩
  have e (j) := w (cp i j) x
  simp only [lo_cp,hi_cp] at e ⊢
  simp only [e]
  exact ⟨fun ⟨j,k,g⟩ => ⟨cp j k,by simpa only [lo_cp,hi_cp] using g⟩,
    fun ⟨_,g⟩ => ⟨_,_,g⟩⟩

end CohenWords.Internal
