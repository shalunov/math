import IU844Pause
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b q D F G r t s p i j n k x d m H code S Z f y z u V : M}
set_option maxHeartbeats 32000000
set_option maxRecDepth 7400

def Entry (code V j s : M) : Prop := ∃ l, App V j l ∧ App code s l

def Past (w c S D code V j x : M) : Prop :=
  ∀ i s, i ∈ᵐ w → Maps s i w → Entry code V j s → BoundWord w c S D i s x

def Jump (w c S D code V i s u : M) : Prop :=
  PrefixEq s u i ∧ ∃ x, App u i x ∧ ∀ j, (∃ l, App V j l) → Past w c S D code V j x

def Origin (w c S D code z V n r u : M) : Prop :=
  EmptySet n ∨ ∃ m j i s, m ∈ᵐ w ∧ Succ m n ∧ Node w D z m r j ∧
    Entry code V j s ∧ Pause w c S D code m i s ∧ Jump w c S D code V i s u

def Schedule (w c S D code z j V l : M) : Prop :=
  ∃ n r d u, n ∈ᵐ w ∧ r ∈ᵐ c ∧ Node w D z n r j ∧ App code u l ∧
    Pause w c S D code n d u ∧ Origin w c S D code z V n r u

theorem FO.entry (code : M) : Internal₃ (Entry code) := by
  intro α V j s hv hj hs
  unfold Entry
  inside

theorem FO.past (w c S D code : M) : Internal₃ (Past w c S D code) := by
  intro α V j x hv hj hx
  unfold Past
  repeat' first | apply FO.maps | apply FO.entry | apply FO.boundWord | in_step

theorem FO.jump (w c S D code : M) : Internal₄ (Jump w c S D code) := by
  intro α V i s u hv hi hs hu
  unfold Jump
  repeat' first | apply FO.pref | apply FO.past | in_step

theorem FO.origin (w c S D code z : M) : Internal₄ (Origin w c S D code z) := by
  intro α V n r u hv hn hr hu
  unfold Origin EmptySet
  repeat' first | apply FO.succ | apply FO.node | apply FO.entry | apply FO.pause |
    apply FO.jump | in_step

theorem FO.schedule (w c S D code z : M) : Internal₃ (Schedule w c S D code z) := by
  intro α j V l hj hv hl
  unfold Schedule
  repeat' first | apply FO.node | apply FO.pause | apply FO.origin | in_step

theorem Entry.single (h : Entry code V j s) (p : Entry code V j u)
    (mv : Maps V i w) (inj : InjectiveGraph code) : s = u := by
  obtain ⟨l,vl,sl⟩ := h
  obtain ⟨k,vk,uk⟩ := p
  obtain rfl := mv.1.unique vl vk
  exact inj s u l sl uk

theorem Entry.prefix_iff {V' : M} (eq : PrefixEq V V' i) (ji : j ∈ᵐ i) :
    Entry code V j s ↔ Entry code V' j s := by
  unfold Entry
  exact exists_congr fun k => and_congr_left fun _ => eq j ji k

namespace Arena
variable (a : Arena w c b S Z D code H z)
include a

theorem past (mw : m ∈ᵐ w) (mv : Maps V m w) :
    ∃ x, x ∈ᵐ w ∧ ∀ j, (∃ l, App V j l) → Past w c S D code V j x := by
  have dp : Internal₂ (Past w c S D code V) :=
    fun hj hx => FO.past w c S D code (FO.const _) hj hx
  have total : ∀ j, j ∈ᵐ m → ∃ x, x ∈ᵐ w ∧ Past w c S D code V j x := by
    intro j _
    by_cases h : ∃ i s, i ∈ᵐ w ∧ Maps s i w ∧ Entry code V j s
    · obtain ⟨i,s,iw,ms,es⟩ := h
      obtain ⟨x,xw,bnd⟩ := a.boundWord iw ms
      refine ⟨x,xw,?_⟩
      intro k u _ mu eu
      obtain rfl := es.single eu mv a.inj
      obtain rfl := a.zf.extSub (ms.1.sameDomain mu.1) (mu.1.sameDomain ms.1)
      exact bnd
    · exact ⟨m,mw,fun i s iw ms e => absurd ⟨i,s,iw,ms,e⟩ h⟩
  obtain ⟨x,xw,bnd⟩ := a.zf.finiteBound a.hw mw _ dp total
  refine ⟨x,xw,?_⟩
  rintro j ⟨l,jl⟩ i s iw ms es f F r run sf k e ki fe
  obtain ⟨u,ux,pu⟩ := bnd j (mv.1.domain jl)
  exact a.zf.transitiveNat a.hw xw u ux e (pu i s iw ms es f F r run sf k e ki fe)

theorem root (nw : n ∈ᵐ w) (en : EmptySet n) (rc : r ∈ᵐ c) (node : Node w D z n r j)
    (V : M) : ∃ l, l ∈ᵐ w ∧ Schedule w c S D code z j V l := by
  obtain ⟨s,ms,_⟩ := a.zf.initial (a.tape rc) (a.zf.natSub a.hw nw)
  obtain ⟨i,u,pu,_⟩ := a.pause nw nw ms
  have uh := (a.hh u).2 ⟨i,pu.2.1,pu.2.2.1⟩
  obtain ⟨l,ul⟩ := a.mc.1.total uh
  exact ⟨l,a.mc.2 _ _ uh ul,n,r,i,u,nw,rc,node,ul,pu,.inl en⟩

theorem child (nw : n ∈ᵐ w) (sm : Succ n m) (rc : r ∈ᵐ c) (node : Node w D z m r j)
    (mv : Maps V j w) (parent : Node w D z n r k) (es : Entry code V k s)
    (ps : Pause w c S D code n i s) :
    ∃ l, l ∈ᵐ w ∧ Schedule w c S D code z j V l := by
  obtain ⟨x,xw,lim⟩ := a.past node.index mv
  obtain ⟨h,sh,hw⟩ := a.hw.1.2 i ps.2.1
  obtain ⟨v,ms,vs,vx⟩ := a.zf.append ps.2.2.1 sh xw
  have mw := a.zf.smem a.hw nw sm
  obtain ⟨d,u,pu,hd,vu⟩ := a.pause mw hw ms
  have uh := (a.hh u).2 ⟨d,pu.2.1,pu.2.2.1⟩
  obtain ⟨l,ul⟩ := a.mc.1.total uh
  exact ⟨l,a.mc.2 _ _ uh ul,m,r,d,u,mw,rc,node,ul,pu,
    .inr ⟨n,k,i,s,nw,sm,parent,es,ps,vs.symm.trans (vu.shorten sh.sub),
      x,(vu i sh.mem x).1 vx,lim⟩⟩

end Arena
end IU844
