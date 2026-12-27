import ProductBounds1794

/-! Order pairs first by maximum coordinate, then by the two coordinates.
Existence of least elements uses well-founded membership only. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {m n w u' v : Obj.{u}}

def Weak (x y : Obj.{u}) := x ∈ y ∨ x.Equiv y

def Peak (x y m : Obj.{u}) := (x.Equiv m ∧ Weak y x) ∨ (y.Equiv m ∧ Weak x y)

def Label (K p m x y : Obj.{u}) :=
  m ∈ K ∧ x ∈ K ∧ y ∈ K ∧ p.Equiv (pairSet x y) ∧ Peak x y m

theorem Weak.move (h : Weak x y) (ex : x.Equiv a) (ey : y.Equiv b) : Weak a b :=
  h.imp (fun e => (PSet.Mem.congr_right ey).mp ((PSet.Mem.congr_left ex).mp e))
    (fun e => ex.symm.trans (e.trans ey))

theorem weak_anti (h : Weak x y) (h' : Weak y x) : x.Equiv y := by
  rcases h with h|h
  · rcases h' with k|k
    · exact (PSet.mem_wf.transGen.irrefl.irrefl x (.tail (.single h) k)).elim
    · exact k.symm
  · exact h

theorem Peak.bounds (h : Peak x y m) : Weak x m ∧ Weak y m := by
  rcases h with ⟨e,r⟩|⟨e,r⟩
  · exact ⟨.inr e,r.move (.refl _) e⟩
  · exact ⟨r.move (.refl _) e,.inr e⟩

theorem Label.same (t : Label K p m x y) (s : Label K p n z w) :
    m.Equiv n ∧ x.Equiv z ∧ y.Equiv w := by
  obtain ⟨ex,ey⟩ := groundPair_inj (t.2.2.2.1.symm.trans s.2.2.2.1)
  have f := t.2.2.2.2
  have h := s.2.2.2.2
  refine ⟨weak_anti ?_ ?_,ex,ey⟩
  · rcases f with e|e
    · exact h.bounds.1.move (ex.symm.trans e.1) (.refl _)
    · exact h.bounds.2.move (ey.symm.trans e.1) (.refl _)
  · rcases h with e|e
    · exact f.bounds.1.move (ex.trans e.1) (.refl _)
    · exact f.bounds.2.move (ey.trans e.1) (.refl _)

theorem Cartesian.labels (s : Cartesian K K S) (ord : OrdinalDomain K) (hp : p ∈ S) :
    ∃ m x y, Label K p m x y := by
  obtain ⟨x,hx,y,hy,e⟩ := (s _).mp hp
  rcases ord.linear x hx y hy with u|u|u
  · exact ⟨y,x,y,hy,hx,hy,e,.inr ⟨.refl _,.inl u⟩⟩
  · exact ⟨y,x,y,hy,hx,hy,e,.inr ⟨.refl _,.inr u⟩⟩
  · exact ⟨x,x,y,hx,hx,hy,e,.inl ⟨.refl _,.inl u⟩⟩

def Earlier (K p q : Obj.{u}) :=
  ∃ m ∈ K, ∃ x ∈ K, ∃ y ∈ K, ∃ n ∈ K, ∃ z ∈ K, ∃ w ∈ K,
    p.Equiv (pairSet x y) ∧ Peak x y m ∧ q.Equiv (pairSet z w) ∧ Peak z w n ∧
    (m ∈ n ∨ (m.Equiv n ∧ (x ∈ z ∨ (x.Equiv z ∧ y ∈ w))))

theorem earlier_iff (t : Label K p m x y) (s : Label K q n z w) :
    Earlier K p q ↔ (m ∈ n ∨ (m.Equiv n ∧ (x ∈ z ∨ (x.Equiv z ∧ y ∈ w)))) := by
  constructor
  · rintro ⟨_,hm,_,hx,_,hy,_,hn,_,hz,_,hw,ep,u,eq,v,h⟩
    obtain ⟨em,ex,ey⟩ := Label.same ⟨hm,hx,hy,ep,u⟩ t
    obtain ⟨en,ez,ew⟩ := Label.same ⟨hn,hz,hw,eq,v⟩ s
    exact h.imp (fun b => (PSet.Mem.congr_right en).mp ((PSet.Mem.congr_left em).mp b))
      (fun ⟨e,a⟩ => ⟨em.symm.trans (e.trans en),a.imp
        (fun b => (PSet.Mem.congr_right ez).mp ((PSet.Mem.congr_left ex).mp b))
        (fun ⟨e',b⟩ => ⟨ex.symm.trans (e'.trans ez),
          (PSet.Mem.congr_right ew).mp ((PSet.Mem.congr_left ey).mp b)⟩)⟩)
  · exact fun h => ⟨_,t.1,_,t.2.1,_,t.2.2.1,_,s.1,_,s.2.1,_,s.2.2.1,
      t.2.2.2.1,t.2.2.2.2,s.2.2.2.1,s.2.2.2.2,h⟩

theorem earlier_linear (ord : OrdinalDomain K) (s : Cartesian K K S) (hp : p ∈ S) (hq : q ∈ S) :
    Earlier K p q ∨ p.Equiv q ∨ Earlier K q p := by
  obtain ⟨_,_,_,t⟩ := s.labels ord hp
  obtain ⟨_,_,_,u⟩ := s.labels ord hq
  rw [earlier_iff t u,earlier_iff u t]
  rcases ord.linear _ t.1 _ u.1 with e|e|e
  · exact .inl (.inl e)
  · rcases ord.linear _ t.2.1 _ u.2.1 with a|a|a
    · exact .inl (.inr ⟨e,.inl a⟩)
    · rcases ord.linear _ t.2.2.1 _ u.2.2.1 with b|b|b
      · exact .inl (.inr ⟨e,.inr ⟨a,b⟩⟩)
      · exact .inr (.inl (t.2.2.2.1.trans ((pairSet_congr a b).trans u.2.2.2.1.symm)))
      · exact .inr (.inr (.inr ⟨e.symm,.inr ⟨a.symm,b⟩⟩))
    · exact .inr (.inr (.inr ⟨e.symm,.inl a⟩))
  · exact .inr (.inr (.inl e))

end IU1794.Extension.Internal.Ordinary.Total
end
