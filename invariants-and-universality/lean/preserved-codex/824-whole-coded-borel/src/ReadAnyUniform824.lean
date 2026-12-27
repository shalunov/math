import ReadAny824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
namespace Brief824.Degree
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : Relative.choice V.toSets)
variable (A : Presentation (coinOrder (V:=V) h z))

/-- Select a single ground sequence and a single real coding the entire
Borel map from a name before fixing a generic. The map reads the name
in every extension in which it denotes a real. -/
theorem uniform_reader (τ : V.obj) :
    ∃ Y p f, events V.toSets Y ∧ code V.toSets p ∧ reads_bits V.toSets Y p ∧
      represented V.toSets p f ∧ Word.allBasic h f ∧
      (∀ r i, real V.toSets r → nat V.toSets i →
        (digit V.toSets f i r ↔ event V.toSets (V.app Y i) r)) ∧
      ∀ {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G),
        real (extension A g).toSets (g.name τ) → ∀ i, nat V.toSets i →
        ((extension A g).app (g.name τ) (check A g i) = (extension A g).one ↔ V.app Y i ∈ G) := by
  obtain ⟨Y,m,t⟩ := ReadAny.name_events h z A true τ
  obtain ⟨p,f,c,b,u,w,r⟩ := inner_reader h m
  refine ⟨Y,p,f,m,c,b,u,w,r,?_⟩
  intro G g rx i ni
  have v := t g i ni
  change g.mem (check A g (V.ordered i V.one)) (g.name τ) ↔ V.app Y i ∈ G at v
  have e : check A g V.one = (target A g).one := old_succ A g V.empty
  rw [old_ordered A g,e] at v
  change (extension A g).atPair (g.name τ) (check A g i) (extension A g).one ↔ _ at v
  refine Iff.trans ?_ v
  have a : (extension A g).mem (check A g i) (extension A g).omega := (old_iff A g i V.omega).mpr ni
  exact ⟨fun eq => eq ▸ (rx.2 _ a).2,fun b => map_at (M:=extension A g) rx b⟩

end Brief824.Degree
