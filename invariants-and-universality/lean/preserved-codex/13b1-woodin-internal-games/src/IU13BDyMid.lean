import IU13BLzIntervalsReduction
import IU13BGmSepGames

/-! Exact dyadic midpoint table in an internal complete ordered field. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

theorem add_both (l : L.Valid) (h : L.lt a b) (s : L.lt c d) :
    L.lt (L.add a c) (L.add b d) := by
  apply chain_lt l (add_shift l h (less l s).1)
  rw [l.add_comm _ _ (less l h).2 (less l s).1,l.add_comm _ _ (less l h).2 (less l s).2]
  exact add_shift l s (less l h).2

theorem add_bound (l : L.Valid) (h : L.lt a b) (s : L.le c d) (m : M.mem c L.X) :
    L.lt (L.add a c) (L.add b d) := by
  rcases s with rfl|s
  · exact add_shift l h m
  exact add_both l h s

def Mid (L : Line M) (a b c : M.obj) :=
  L.lt a c ∧ L.lt c b ∧ L.add c c = L.add a b

theorem midpoint (l : L.Valid) (h : L.lt a b) : ∃ c, Mid L a b c := by
  obtain ⟨ha,hb⟩ := less l h
  have s := add_in l ha hb
  have p := chain_lt l l.pos (lt_add l l.one l.pos)
  obtain ⟨r',m,e⟩ := pos_inv l p
  let w := L.add a b
  let c := L.mul w r'
  have hc : M.mem c L.X := mul_in l s (less l m).2
  have eq : L.add c c = w := by
    have j := l.distrib c _ _ hc l.one l.one
    rw [l.mul_one _ hc] at j
    rw [←j,l.mul_comm _ _ hc (less l p).2]
    unfold c w
    rw [l.mul_comm _ _ s (less l m).2,←l.mul_assoc _ _ _ (less l p).2 (less l m).2 s,e,
      l.mul_comm _ _ l.one s,l.mul_one _ s]
  change L.add c c = L.add a b at eq
  refine ⟨c,?_,?_,eq⟩
  · rcases l.total _ _ ha hc with e'|k|k
    · rw [←e',l.add_comm _ _ ha hb] at eq
      exact (not_back l (add_shift l h ha) (.inl eq.symm)).elim
    · exact k
    · exact (not_back l (add_both l k (chain_lt l k h)) (.inl eq.symm)).elim
  · rcases l.total _ _ hc hb with e'|k|k
    · rw [e'] at eq
      exact (not_back l (add_shift l h hb) (.inl eq)).elim
    · exact k
    · exact (not_back l (add_both l (chain_lt l h k) k) (.inl eq)).elim

def Table (L : Line M) (F : M.obj) :=
  M.Map F L.order L.X ∧ ∀ a b c, L.lt a b → M.atPair F (M.ordered a b) c → Mid L a b c

theorem table (l : L.Valid) : ∃ F, Table L F := by
  obtain ⟨P,h,m,_,s⟩ := l.tables
  obtain ⟨R,z⟩ := M.relate L.order L.X (push L.plus (M.env L.order))
    (fun t => ∃ a b i y, t 0 = M.ordered a b ∧ i = M.ordered (t 1) (t 1) ∧
      M.atPair (t 2) (t 0) y ∧ M.atPair (t 2) i y ∧ M.atPair (t 3) a (t 1) ∧
      M.atPair (t 3) (t 1) b) (by int16410)
  change M.Rel L.order L.X R (fun x c => ∃ a b i y, x = M.ordered a b ∧ i = M.ordered c c ∧
    M.atPair L.plus x y ∧ M.atPair L.plus i y ∧ L.lt a c ∧ L.lt c b) at z
  obtain ⟨f,g,d⟩ := select z fun x hx => by
    obtain ⟨a,b,_,_,rfl⟩ := (h _).mp (s _ hx)
    obtain ⟨c,v,w,k⟩ := midpoint l (a := a) (b := b) hx
    have t' := (less l v).2
    have u' : M.atPair L.plus (M.ordered c c) (L.add c c) :=
      (m.2 _ ((h _).mpr ⟨_,_,t',t',rfl⟩)).2
    rw [k] at u'
    exact ⟨c,t',_,_,_,_,rfl,rfl,(m.2 _ (s _ hx)).2,u',v,w⟩
  refine ⟨f,g,?_⟩
  intro a b c hab hc
  rw [←map_at g hc]
  obtain ⟨x,y,_,_,w,rfl,k,k',u',v'⟩ := d (M.ordered a b) hab
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) w
  exact ⟨u',v',(map_at m k').trans (map_at m k).symm⟩

end IU13B.ModelBT.Line.Dyad
