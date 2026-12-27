import PositiveBanachCuts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t : M.obj} {a b c d : MagnitudeCut s}

def Parts (z : M.obj) (a b : MagnitudeCut s) :=
  (z = M.ordered M.empty a.obj ∧ b = 0) ∨
  (z = M.ordered M.one b.obj ∧ a = 0 ∧ b ≠ 0)

def Represents (z : M.obj) (a b : MagnitudeCut s) :=
  ∃ i j, Parts z i j ∧ a + j = b + i

theorem Parts.rep (h : Parts z a b) : Represents z a b := ⟨a,b,h,by grind⟩

theorem Parts.mem (l : SignedLine M s.Q s.R S) (h : Parts z a b) : M.mem z S := by
  apply (l _).mpr
  rcases h with ⟨g,_⟩|⟨g,_,n⟩
  · exact .inl ⟨_,a.valid,g⟩
  exact .inr ⟨_,b.valid,fun e => n (MagnitudeCut.unique e),g⟩

theorem parts_of (s : ScalarSystem M) (l : SignedLine M s.Q s.R S) (h : M.mem z S) :
    ∃ a b : MagnitudeCut s, Parts z a b := by
  rcases (l _).mp h with ⟨_,k,g⟩|⟨_,k,n,g⟩
  · exact ⟨⟨_,k⟩,0,.inl ⟨g,rfl⟩⟩
  exact ⟨0,⟨_,k⟩,.inr ⟨g,rfl,fun e => n (congrArg MagnitudeCut.obj e)⟩⟩

theorem Parts.unique (h : Parts z a b) (k : Parts z c d) : a = c ∧ b = d := by
  rcases h with ⟨p,rfl⟩|⟨p,rfl,_⟩ <;> rcases k with ⟨q,rfl⟩|⟨q,rfl,_⟩ <;>
    have r := ordered_inj (p.symm.trans q)
  · exact ⟨MagnitudeCut.unique r.2,rfl⟩
  · exact (M.succ_ne _ r.1.symm).elim
  · exact (M.succ_ne _ r.1).elim
  · exact ⟨rfl,MagnitudeCut.unique r.2⟩

theorem represent (a b : MagnitudeCut s) : ∃ z, Represents z a b := by
  rcases val_compare a b with h|h
  · obtain ⟨i,rfl⟩ := val_diff h
    by_cases v : i = 0
    · exact ⟨_,0,0,.inl ⟨rfl,rfl⟩,by rw [v]; grind⟩
    exact ⟨_,0,i,.inr ⟨rfl,rfl,v⟩,by grind⟩
  obtain ⟨i,rfl⟩ := val_diff h
  exact ⟨_,i,0,.inl ⟨rfl,rfl⟩,by grind⟩

theorem Represents.mem (l : SignedLine M s.Q s.R S) (h : Represents z a b) : M.mem z S := by
  obtain ⟨_,_,e,_⟩ := h
  exact e.mem l

theorem Represents.transfer (h : Represents z a b) (eq : a+d = b+c) : Represents z c d := by
  obtain ⟨i,j,p,v⟩ := h
  exact ⟨i,j,p,by grind⟩

theorem Represents.cross (h : Represents z a b) (k : Represents z c d) :
    a+d = b+c := by
  obtain ⟨i,j,p,v⟩ := h
  obtain ⟨i',j',q,w⟩ := k
  obtain ⟨rfl,rfl⟩ := p.unique q
  grind

theorem Represents.unique (h : Represents z a b) (k : Represents t a b) : z = t := by
  obtain ⟨i,j,p,v⟩ := h
  obtain ⟨i',j',q,w⟩ := k
  have d' (x y : MagnitudeCut s) (e : x+y = 0) (n : y ≠ 0) : False := by
    rw [Lean.Grind.Semiring.add_comm] at e
    exact n (val_unique (e ▸ val_left _ _) (val_zero _))
  rcases p with ⟨r,rfl⟩|⟨r,rfl,m⟩ <;> rcases q with ⟨u,rfl⟩|⟨u,rfl,n⟩
  · rw [r,u,show i = i' by grind]
  · exact (d' i j' (by grind) n).elim
  · exact (d' i' j (by grind) m).elim
  rw [r,u,show j = j' by grind]

end IU1796.History
