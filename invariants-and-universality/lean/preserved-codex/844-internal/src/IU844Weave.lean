import IU844LawBridge
import ICAD
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000


def ThreadAt (D x y i v : M) : Prop :=
  (∃ n, App D n i ∧ App x n v) ∨ (∃ n j, App D n j ∧ Succ j i ∧ App y n v)

def Weave (D x y p : M) : Prop := ∀ i v, App p i v ↔ ThreadAt D x y i v

theorem FO.weave (D : M) : Internal₃ (Weave D) := by
  intro α x y p hx hy hp
  unfold Weave ThreadAt
  repeat' first | apply FO.succ | in_step

theorem Weave.same (u : Weave D x y p) (v : Weave D x y t)
    (gp : Graph p i) (gt : Graph t j) (zf : ZF M) : p = t := by
  have h : ∀ p t i, Graph p i → Weave D x y p → Weave D x y t → Sub p t := by
    intro a b k ga ha hb r ra
    obtain ⟨l,m,_,o⟩ := ga.1 r ra
    obtain ⟨q,qb,oq⟩ := (hb l m).2 ((ha l m).1 ⟨r,ra,o⟩)
    exact zf.ordered_unique oq o ▸ qb
  exact zf.extSub (h _ _ _ gp u v) (h _ _ _ gt v u)

theorem Weave.samePair {x' y' : M} (u : Weave D x y p) (v : Weave D x' y' p)
    (mx : Maps x w w) (my : Maps y w w) (mx' : Maps x' w w) (my' : Maps y' w w)
    (gp : Graph p w) (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) : x = x' ∧ y = y' := by
  constructor
  · refine zf.graph_ext mx.1 mx'.1 ?_
    intro i iw k
    obtain ⟨j,dj⟩ := hd.1.1.total iw
    obtain ⟨a,ia⟩ := mx.1.total iw
    obtain ⟨b,ib⟩ := mx'.1.total iw
    obtain rfl := gp.unique ((u j a).2 (.inl ⟨i,dj,ia⟩)) ((v j b).2 (.inl ⟨i,dj,ib⟩))
    exact ⟨fun h => mx.1.unique ia h ▸ ib,fun h => mx'.1.unique ib h ▸ ia⟩
  · refine zf.graph_ext my.1 my'.1 ?_
    intro i iw k
    obtain ⟨j,dj⟩ := hd.1.1.total iw
    obtain ⟨l,sj,_⟩ := hw.1.2 j (hd.1.2 _ _ iw dj)
    obtain ⟨a,ia⟩ := my.1.total iw
    obtain ⟨b,ib⟩ := my'.1.total iw
    obtain rfl := gp.unique ((u l a).2 (.inr ⟨i,j,dj,sj,ia⟩)) ((v l b).2 (.inr ⟨i,j,dj,sj,ib⟩))
    exact ⟨fun h => my.1.unique ia h ▸ ib,fun h => my'.1.unique ib h ▸ ia⟩

theorem DoubleRun.weave (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (mx : Maps x w w) (my : Maps y w w) : ∃ p, Maps p w w ∧ Weave D x y p := by
  have dr : Internal₂ (ThreadAt D x y) := by
    intro α i v hi hv
    unfold ThreadAt
    repeat' first | apply FO.succ | in_step
  have tot : ∀ i, i ∈ᵐ w → ∃! v, ThreadAt D x y i v := by
    intro i iw
    rcases hd.parity zf hw iw with ⟨n,dn⟩|⟨n,j,dn,sj⟩
    · obtain ⟨v,xv⟩ := mx.1.total (hd.1.1.domain dn)
      refine ⟨v,.inl ⟨n,dn,xv⟩,?_⟩
      rintro u (⟨m,dm,xu⟩|⟨m,j,dm,sj,_⟩)
      · obtain rfl := hd.injective zf hw _ _ _ dm dn
        exact mx.1.unique xu xv
      · exact absurd (hd.even zf hw dn) (hd.odd zf hw dm sj)
    · obtain ⟨v,yv⟩ := my.1.total (hd.1.1.domain dn)
      refine ⟨v,.inr ⟨n,j,dn,sj,yv⟩,?_⟩
      rintro u (⟨m,dm,_⟩|⟨m,k,dm,sk,yu⟩)
      · exact absurd (hd.even zf hw dm) (hd.odd zf hw dn sj)
      · obtain rfl := zf.succInject sk sj
        obtain rfl := hd.injective zf hw _ _ _ dm dn
        exact my.1.unique yu yv
  obtain ⟨p,gp,rep⟩ := zf.graphOf _ w dr tot
  refine ⟨p,⟨gp,?_⟩,?_⟩
  · intro i v _ h
    rcases ((rep i v).1 h).2 with ⟨_,_,a⟩|⟨_,_,_,_,a⟩
    · exact mx.2 _ _ (mx.1.domain a) a
    · exact my.2 _ _ (my.1.domain a) a
  · intro i v
    refine (rep i v).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    rcases h with ⟨_,a,_⟩|⟨_,_,a,s,_⟩
    · exact hd.1.2 _ _ (hd.1.1.domain a) a
    · exact zf.smem hw (hd.1.2 _ _ (hd.1.1.domain a) a) s


end IU844
