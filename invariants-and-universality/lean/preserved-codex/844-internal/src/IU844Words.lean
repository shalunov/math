import IU844Fan

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c coin H code b n a X z o y v t G : M}
set_option maxHeartbeats 18500000

theorem Two.sub (b2 : Two b) (zf : ZF M) (hw : Omega w) : Sub b w := by
  obtain ⟨z,o,hz,so,sb⟩ := b2
  exact zf.natSub hw (zf.smem hw (zf.smem hw (zf.zmem hw hz) so) sb)

theorem Maps.widen {f A : M} (mf : Maps f A b) (sub : Sub b w) : Maps f A w :=
  ⟨mf.1,fun i k hi hk => sub _ (mf.2 i k hi hk)⟩

def Marks (z o X i k : M) : Prop :=
  (i ∈ᵐ X ∧ k = o) ∨ (¬ i ∈ᵐ X ∧ k = z)

theorem ZF.mark (zf : ZF M) (X n z o : M) (sd : Succ o b) (so : Succ z o) :
    ∃ s, Maps s n b ∧ ∀ i k, App s i k ↔ i ∈ᵐ n ∧ Marks z o X i k := by
  have d : Internal₂ (Marks z o X) := by
    intro α x y hx hy
    unfold Marks
    inside
  have tot : ∀ i, i ∈ᵐ n → ∃! k, Marks z o X i k := by
    intro i _
    by_cases pos : i ∈ᵐ X
    · exact ⟨o,.inl ⟨pos,rfl⟩,fun _ h => h.elim And.right (fun k => absurd pos k.1)⟩
    · exact ⟨z,.inr ⟨pos,rfl⟩,fun _ h => h.elim (fun k => absurd k.1 pos) And.right⟩
  obtain ⟨s,g,r⟩ := zf.graphOf (Marks z o X) n d tot
  refine ⟨s,⟨g,?_⟩,r⟩
  intro i k _ app
  rcases ((r i k).1 app).2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact sd.mem
  · exact sd.sub _ so.mem

def Marked (n b z o X s : M) : Prop :=
  Maps s n b ∧ ∀ i, i ∈ᵐ n → (i ∈ᵐ X ↔ App s i o) ∧ (¬ i ∈ᵐ X ↔ App s i z)

theorem FO.marked (n b z o : M) : Internal₂ (Marked n b z o) := by
  intro α x y hx hy
  unfold Marked
  repeat' first | apply FO.maps | in_step

theorem ZF.marked (zf : ZF M) (n X : M) (so : Succ z o) (sb : Succ o b) :
    ∃! s, Marked n b z o X s := by
  obtain ⟨s,ms,r⟩ := zf.mark X n z o sb so
  have oz : ¬ o = z := fun e => zf.not_mem_self _ (e ▸ so.mem)
  refine ⟨s,⟨ms,?_⟩,?_⟩
  · intro i hi
    rw [r i o,r i z]
    simp only [Marks,hi,oz,Ne.symm oz,and_true,true_and,and_false,or_false,false_or]
  · intro u hu
    apply zf.graph_ext hu.1.1 ms.1
    intro i hi k
    obtain ⟨v,hv⟩ := ms.1.total hi
    have av : App u i v := by
      rcases ((r i v).1 hv).2 with ⟨ix,rfl⟩|⟨ix,rfl⟩
      · exact (hu.2 i hi).1.mp ix
      · exact (hu.2 i hi).2.mp ix
    exact ⟨fun h => hu.1.1.unique av h ▸ hv,fun h => ms.1.unique hv h ▸ av⟩

theorem Maps.bits {f : M} (mf : Maps f n b) (zf : ZF M)
    (ez : EmptySet z) (so : Succ z o) (sb : Succ o b) :
    ∃ X, Sub X n ∧ Marked n b z o X f := by
  obtain ⟨X,h⟩ := zf.sep (fun i => App f i o) n (by inside)
  refine ⟨X,fun i hi => ((h i).1 hi).1,mf,fun i hi => ?_⟩
  rw [h i,and_iff_right hi]
  refine ⟨Iff.rfl,⟨?_,?_⟩⟩
  · intro no
    obtain ⟨k,app⟩ := mf.1.total hi
    rcases (sb k).1 (mf.2 i k hi app) with l|rfl
    · rcases (so k).1 l with xid|rfl
      · exact absurd xid (ez _)
      · exact app
    · exact absurd app no
  · intro az ao
    exact zf.not_mem_self _ (mf.1.unique az ao ▸ so.mem)

theorem Fair.wordBound (hf : Fair w c coin) (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w)
    (b2 : Two b) (hist : Histories w H) (mc : Maps code H w) :
    ∃ j, j ∈ᵐ w ∧ ∀ s k, Maps s n b → App code s k → k ∈ᵐ j := by
  have bw := b2.sub zf hw
  obtain ⟨z,o,ez,so,sb⟩ := b2
  obtain ⟨r,rc⟩ := hf.point zf hw
  obtain ⟨_,_,_,_,d,hd,⟨P,hp,e,he,_⟩,_⟩ := hf.2 n r hn rc
  let R := fun i k => ∃ X s, App e i X ∧ Marked n b z o X s ∧ App code s k
  have dr : Internal₂ R := by
    intro α x y hx hy
    unfold R
    repeat' first | apply FO.marked | in_step
  have tr : ∀ i, i ∈ᵐ d → ∃ k, k ∈ᵐ w ∧ R i k := by
    intro i hi
    obtain ⟨X,hiX⟩ := he.1.1.total hi
    obtain ⟨s,ms,_⟩ := zf.marked n X so sb
    have sh := (hist s).2 ⟨n,hn,ms.1.widen bw⟩
    obtain ⟨k,hk⟩ := mc.1.total sh
    exact ⟨k,mc.2 s k sh hk,X,s,hiX,ms,hk⟩
  obtain ⟨j,hj,le⟩ := zf.finiteBound hw hd R dr tr
  refine ⟨j,hj,?_⟩
  intro s k ms sk
  obtain ⟨X,xn,mark⟩ := ms.bits zf ez so sb
  obtain ⟨i,hi,ix⟩ := he.2 X ((hp X).2 xn)
  obtain ⟨l,lj,Y,u,iy,mu,ul⟩ := le i hi
  obtain rfl := he.1.1.unique ix iy
  obtain rfl := (zf.marked n X so sb).unique mark mu
  exact mc.1.unique ul sk ▸ lj

end IU844
