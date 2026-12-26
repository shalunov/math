import IU851Play
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600

theorem first_overlap {s y : M.obj} {p r : Fn M}
    (a : score s p r y) (b : score s r (fun j => p (S j)) y) :
    M.mem y (read M s (p 0).v) := by
  obtain ⟨i,hi,qi⟩ := a
  obtain ⟨j,hj,tj⟩ := b
  rcases casesN i with rfl|⟨k,rfl⟩
  · exact hi
  rcases total (S k) j with le|lt
  · exact (tj k (tll (IU823FO.next _) le) hi).elim
  · exact (qi j lt hj).elim

theorem second_cover {s A y : M.obj} (inc : Increasing M s) (un : Unites M s A)
    (mem : M.mem y A) {p q r t : Fn M} (hq : Inside q) (ht : Inside t)
    (f : ∀ i, q i ≤ r i) (g : ∀ i, t i ≤ p (S i)) (l : ∀ i, i ≤ r i)
    (a : ¬ score s p q y) (b : ¬ score s r t y) : False := by
  have missed (i : N M) : ∀ j, j < i →
      ¬ M.mem y (read M s (q j).v) ∧ ¬ M.mem y (read M s (t j).v) := by
    apply D.ind (r:=fun i => ∀ j, j < i →
      ¬ M.mem y (read M s (q j).v) ∧ ¬ M.mem y (read M s (t j).v)) _ _ _ i
    · obtain ⟨u,hu⟩ := hq
      obtain ⟨v,hv⟩ := ht
      rw [←hu.fun_eq,←hv.fun_eq]
      fd
    · exact fun j hj => (lt0 j hj).elim
    intro k ih j hj
    have ne : ¬ M.mem y (read M s (q k).v) :=
      fun e => b ⟨k,inc _ _ (f k) _ e,fun d hd => (ih d hd).2⟩
    rcases ltS.mp hj with rfl|lt
    · refine ⟨ne,fun e => a ⟨_,inc _ _ (g _) _ e,?_⟩⟩
      intro d hd
      rcases ltS.mp hd with rfl|lt
      · exact ne
      · exact (ih _ lt).1
    · exact ih _ lt
  obtain ⟨i,hi⟩ := (un _).mp mem
  exact b ⟨i,inc _ _ (l i) _ hi,fun j hj => (missed i j hj).2⟩

/-- Countable continuity of the membership functional, from the model's AD.
The proof never chooses an external enumeration of an internal family. -/
theorem membership_continuous {Y W : M.obj} (ad : AD M) (h : Ultra M Y W)
    {s A : M.obj} (seq : Seq M (fun B => M.sub B Y) s) (inc : Increasing M s)
    (un : Unites M s A) : M.mem A W ↔ ∃ i : N M, M.mem (read M s i.v) W := by
  have sub : M.sub A Y := by
    intro y hy
    obtain ⟨i,hi⟩ := (un _).mp hy
    exact seq.2 i _ hi
  constructor
  · intro large
    obtain ⟨u,hu,win|win⟩ := game Y W s ad
    · obtain ⟨p,r,hp,hr,h1,h2⟩ := first_twins hu
      have left := win p r hp hr h1
      have right := win r _ hr (succ_inside hp) h2
      refine ⟨p 0,h.up _ _ (h.inter _ _ left right) ?_ (seq.2 _)⟩
      intro y hy
      obtain ⟨a,b⟩ := (mem_meet _ _ _).mp hy
      exact first_overlap ((tally_mem Y s hp hr y).mp a).2
        ((tally_mem Y s hr (succ_inside hp) y).mp b).2
    · obtain ⟨p,q,r,t,hp,hq,hr,ht,e1,e2,f,g,l⟩ := second_twins hu
      have neg {x z : Fn M} (hx : Inside x) (hz : Inside z)
          (bad : ¬ M.mem (tally Y s x z) W) :
          M.mem (compl M Y (tally Y s x z)) W :=
        (h.decide _ (fun y hy => ((tally_mem Y s hx hz y).mp hy).1)).resolve_left bad
      have co := h.inter _ _ (neg hp hq (win p q hp hq e1)) (neg hr ht (win r t hr ht e2))
      obtain ⟨y,hy,cy⟩ := choices h large co
      obtain ⟨a,b⟩ := (mem_meet _ _ _).mp cy
      exact (second_cover inc un hy hq ht f g l
        (fun sc => ((mem_compl _ _ _).mp a).2 ((tally_mem Y s hp hq y).mpr ⟨sub _ hy,sc⟩))
        (fun sc => ((mem_compl _ _ _).mp b).2 ((tally_mem Y s hr ht y).mpr ⟨sub _ hy,sc⟩))).elim
  · rintro ⟨i,hi⟩
    exact h.up _ _ hi (fun y hy => (un y).mpr ⟨i,hy⟩) sub

#print axioms membership_continuous
end IU851
