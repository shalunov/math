import IU844CompactPrice
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D H code μ r s t u f g n j x y k i d A V E P coin ε o z L' N W Y m : M}
set_option maxHeartbeats 29000000
set_option maxRecDepth 7800

/-- A map on finite words, with a prescribed bound for reading each output digit.
The input length N and the word map can vary with the depth L'. -/
def WordMap (μ N L' W Y g : M) : Prop :=
  Maps g W Y ∧ (∀ n i, n ∈ᵐ L' → App μ n i → Sub i N) ∧
  ∀ n i s u y x, n ∈ᵐ L' → App μ n i → App g s y → App g u x → PrefixEq s u i →
    ∀ v, App y n v ↔ App x n v

def Realizes (c N L' g f : M) : Prop :=
  ∀ t s x y, t ∈ᵐ c → App g s y → App f t x → PrefixEq s t N → PrefixEq y x L'

namespace Reader
variable (a : Reader w c b D H code μ)
include a

theorem indexEq (p : Address w D code μ s n k) (q : Address w D code μ t m k)
    (mi : App μ n i) : n = m ∧ PrefixEq s t i := by
  obtain ⟨l,u,j,ml,_,us,uj,pj⟩ := p
  obtain ⟨d,v,h,md,_,vt,vh,ph⟩ := q
  obtain ⟨rfl,rfl⟩ := pj.injective ph a.zf a.hw a.hd
    (a.mc.2 u j (a.mc.1.domain uj) uj) (a.mc.2 v h (a.mc.1.domain vh) vh)
  obtain rfl := a.inj _ _ j uj vh
  obtain rfl := a.mm.1.unique mi ml
  obtain rfl := a.mm.1.unique mi md
  exact ⟨rfl,us.symm.trans vt⟩

theorem realize (lw : L' ∈ᵐ w) (fy : FuncSpace L' b Y) (map : WordMap μ N L' W Y g) :
    ∃ r f, r ∈ᵐ c ∧ Decoder w c D code μ r f ∧ Realizes c N L' g f := by
  obtain ⟨z,o,ez,so,sb⟩ := a.tb
  let R := fun k => ∃ s y n, n ∈ᵐ L' ∧ App g s y ∧ App y n o ∧ Address w D code μ s n k
  obtain ⟨B,hB⟩ := a.zf.sep R w (by
    unfold R
    repeat' first | apply FO.address | in_step)
  obtain ⟨r,mr,_⟩ := a.zf.marked w B so sb
  have rc := (a.cb r).2 mr.1
  obtain ⟨f,df⟩ := a.decoder rc
  refine ⟨r,f,rc,df,?_⟩
  intro t s x y tc sy tx st n nl v
  have nw := a.zf.natSub a.hw lw n nl
  have my := (fy y).1 (map.1.2 _ _ (map.1.1.domain sy) sy)
  have mx := (a.cb x).1 (df.1.2 t x tc tx)
  obtain ⟨i,mi⟩ := a.mm.1.total nw
  obtain ⟨k,pk,_⟩ := a.addr tc nw
  have sk := a.move pk mi (st.shorten (map.2.1 n i nl mi)).symm
  have same : k ∈ᵐ B ↔ App y n o := by
    refine ⟨?_,fun yo => (hB k).2 ⟨pk.value,s,y,n,nl,sy,yo,sk⟩⟩
    intro kb
    obtain ⟨_,u,p,m,_,up,po,uk⟩ := (hB k).1 kb
    obtain ⟨rfl,su⟩ := a.indexEq sk uk mi
    exact (map.2.2 _ _ _ _ _ _ nl mi sy up su o).2 po
  obtain ⟨l,yl⟩ := my.1.total nl
  have rl : App r k l := by
    rcases (sb l).1 (my.2 n l nl yl) with lo|rfl
    · obtain rfl := ((so l).1 lo).resolve_left (ez l)
      exact (mr.2 k pk.value).2.mp (fun h => a.zf.not_mem_self _
        (my.1.unique yl (same.mp h) ▸ so.mem))
    · exact (mr.2 k pk.value).1.mp (same.mpr yl)
  have xl := df.2 t x tx n k l nw pk rl
  exact ⟨fun p => my.1.unique yl p ▸ xl,fun p => mx.1.unique xl p ▸ yl⟩

end Reader
end IU844
