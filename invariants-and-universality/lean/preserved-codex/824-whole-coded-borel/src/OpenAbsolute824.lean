import MeasureUp824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

open Syntax UnionCode Run
variable {U : M.obj}
include h
theorem absolute_open (U : M.obj) :
    coded (fun c : Context M => fun _ => openCover c.B (c.j.i U) c.x) := by
  obtain ⟨W,d⟩ := Word.mark_table h
  obtain ⟨F,m,e⟩ := h.tabulate (D := M.omega) (Y := M.singleton U) (fun _ y => y = U)
    (.eq 0 3) (fun _ => U) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ => ⟨U,(h.pair_spec ..).mpr (.inl rfl),rfl,fun _ g => g⟩)
  have a := requirements h (left_code h) (Word.pos_rel h) (Word.neg_rel h)
  refine recode (some_of h a (open_rows_in h W m)) ?_
  intro c i
  constructor
  · rintro ⟨k,⟨n,v,b,s,u,ms,g⟩,l⟩
    rw [e _ i.property] at u
    obtain ⟨n',v',b',t⟩ := (pattern_iff h d c k).mp l
    obtain ⟨rfl,rfl⟩ := Address.unique c.j.outside b' ((c.j.idx_iff ..).mpr b)
    refine ⟨_,_,(c.j.mem ..).mpr u,(c.j.nat_iff _).mpr b.1,word_up c.j ms,?_⟩
    intro j jn
    obtain ⟨j,jm,rfl⟩ := c.j.unpack jn
    apply c.j.outside.bit_present (c.rx.2 _ ((c.j.nat_iff _).mpr (h.lt_nat b.1 jm))).1
      ((word_up c.j ms).2 _ jn).1
    rw [← t _ jn,c.j.at_pair,g _ jm,c.j.app ms jm,← c.j.one]
    exact ⟨congrArg c.j.i,c.j.inj⟩
  · rintro ⟨s,n,us,nn,ms,z⟩
    obtain ⟨s,u,rfl⟩ := c.j.unpack us
    obtain ⟨n,nm,rfl⟩ := c.j.nat_back nn
    rw [← c.j.two,c.j.map_iff] at ms
    obtain ⟨B,b⟩ := h.separation (cell 1 0 2) (push s fun _ => M.one) n
    obtain ⟨v,nv,g⟩ := Word.cover h B n nm
    have y : pattern M W n v s := by
      intro j jn
      rw [d _ _ nv (h.lt_nat nm jn),g _ (h.lt_nat nm jn),b,cell_ok _ h]
      simp only [push,jn,true_and,h.cell_app ms jn]
    let k := pair h ⟨n,nm⟩ ⟨v,nv⟩
    have p : idx M n v k.val := Indexed.index h ⟨n,nm⟩ ⟨v,nv⟩
    refine ⟨k,⟨n,v,p,s,?_,ms,y⟩,(pattern_iff h d c k).mpr ⟨_,_,(c.j.idx_iff ..).mpr p,?_⟩⟩
    · rwa [e _ i.property]
    intro j jn
    obtain ⟨j,jm,rfl⟩ := c.j.unpack jn
    rw [c.j.at_pair,y _ jm,z _ jn,c.j.app ms jm,← c.j.one]
    exact ⟨congrArg c.j.i,c.j.inj⟩

theorem trim_domain (cd : code M d) (U : M.obj) :
    ∃ a, code M a ∧ ∀ (N : Sets.{u}) (j : Inner M N) (x : N.obj), real N x →
      (event N (j.i a) x ↔ event N (j.i d) x ∧ ¬openCover N (j.i U) x) := by
  obtain ⟨a,b,c⟩ := export_code h (conj h (membership h cd) (complement h (absolute_open h U)))
  refine ⟨a,b,?_⟩
  intro N j x rx
  have y := c ⟨N,j,x,x,rx,rx⟩ (zero h)
  change (eval N (j.i a) x x (j.i M.empty) ↔ _) at y
  rw [j.empty] at y
  exact y
end Brief824.Degree
