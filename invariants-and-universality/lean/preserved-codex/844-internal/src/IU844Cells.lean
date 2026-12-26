import IU844Tree
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b q D F G r t s p i j n k x d m H code S Z f y z u V T : M}
set_option maxHeartbeats 34000000
set_option maxRecDepth 8100

def OrderedTree (w c S D code z T : M) : Prop :=
  Maps T w w ∧ ∀ j V l, j ∈ᵐ w → Maps V j w → PrefixEq V T j → App T j l →
    (∃ v, v ∈ᵐ w ∧ Schedule w c S D code z j V v) → Schedule w c S D code z j V l

def Cell (w c S D code z T n r i s : M) : Prop :=
  Pause w c S D code n i s ∧ ∃ j, Node w D z n r j ∧ Entry code T j s

def Link (w c S D code z T n r i s u : M) : Prop :=
  Cell w c S D code z T n r i s ∧ PrefixEq s u i ∧
  ∃ x, App u i x ∧ ∀ m j k, Succ n m → Node w D z m r j → k ∈ᵐ j →
    Past w c S D code T k x

theorem FO.cell (w c S D code z T : M) : Internal₄ (Cell w c S D code z T) := by
  intro α n r i s hn hr hi hs
  unfold Cell
  repeat' first | apply FO.node | apply FO.pause | apply FO.entry | in_step

structure Forest (w c b S Z D code H z T : M) : Prop extends Arena w c b S Z D code H z where
  tree : OrderedTree w c S D code z T

theorem Arena.forest (a : Arena w c b S Z D code H z) :
    ∃ T, Forest w c b S Z D code H z T := by
  obtain ⟨T,mt,step⟩ := a.zf.selectRun a.hw (FO.schedule w c S D code z)
  exact ⟨T,a,mt,step⟩

namespace Forest
variable (a : Forest w c b S Z D code H z T)
include a

theorem cells (nw : n ∈ᵐ w) (rc : r ∈ᵐ c) :
    ∃ i s, Cell w c S D code z T n r i s ∧
      ∀ m, m ∈ᵐ w → Succ m n → ∃ d t, Link w c S D code z T m r d t s := by
  have mr := a.toArena.tape rc
  let P := fun n => ∃ i s, Cell w c S D code z T n r i s ∧
      ∀ m, m ∈ᵐ w → Succ m n → ∃ d t, Link w c S D code z T m r d t s
  have dlink : Internal₄ (fun m i s u => Link w c S D code z T m r i s u) := by
    intro α m i s u hm hi hs hu
    unfold Link
    repeat' first | apply FO.cell | apply FO.pref | apply FO.succ | apply FO.node | apply FO.past | in_step
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    repeat' first | apply FO.cell | apply FO.succ | apply dlink | in_step
  have step : ∀ n, n ∈ᵐ w → (∀ m, m ∈ᵐ w → Succ m n → P m) → P n := by
    intro n hn prev
    obtain ⟨j,node,_⟩ := mr.node a.zf a.hw a.hd a.zero hn
    obtain ⟨V,mv,vt⟩ := a.zf.initial a.tree.1 (a.zf.natSub a.hw node.index)
    obtain ⟨l,tl⟩ := a.tree.1.1.total node.index
    have ex : ∃ v, v ∈ᵐ w ∧ Schedule w c S D code z j V v := by
      rcases a.zf.naturalCases a.hw hn with e|⟨m,mw,sm⟩
      · exact a.toArena.root hn e rc node V
      obtain ⟨i,s,⟨ps,k,pk,es⟩,_⟩ := prev m mw sm
      obtain ⟨k',kj,pk'⟩ := node.parent a.zf a.hw a.hd mw sm
      obtain rfl := (mr.node a.zf a.hw a.hd a.zero mw).unique pk pk'
      exact a.toArena.child mw sm rc node mv pk ((Entry.prefix_iff vt kj).2 es) ps
    obtain ⟨n',r',d,u,hw',_,nd,ul,pu,origin⟩ := a.tree.2 j V l node.index mv vt tl ex
    obtain ⟨rfl,eq⟩ := node.ident nd a.zf a.hw a.hd a.zero hn hw'
    refine ⟨d,u,⟨pu,j,node,l,tl,ul⟩,?_⟩
    intro m mw sm
    rcases origin with e|⟨p,k,i,s,_,sp,pk,es,ps,su,x,ux,bound⟩
    · exact absurd sm.mem (e m)
    obtain rfl := a.zf.succInject sm sp
    have pk' := pk.near (eq.shorten sm.sub).symm
    have kj := mv.1.domain es.choose_spec.1
    refine ⟨i,s,⟨ps,k,pk',(Entry.prefix_iff vt kj).1 es⟩,su,x,ux,?_⟩
    intro m' j' k' sm' node' kj'
    obtain rfl := a.zf.succUnique sm sm'
    obtain rfl := (mr.node a.zf a.hw a.hd a.zero hn).unique node node'
    intro d' s' dw ms' entry
    exact bound k' (mv.1.total kj') d' s' dw ms' ((Entry.prefix_iff vt kj').2 entry)
  refine a.zf.inductionOn a.hw P dp ?_ ?_ n nw
  · exact fun e he => step e (a.zf.zmem a.hw he)
      (fun m _ sm => absurd sm.mem (he m))
  · intro m n' hm sn ih
    exact step n' (a.zf.smem a.hw hm sn) (fun k _ sk => (a.zf.succInject sn sk) ▸ ih)

theorem unique (nw : n ∈ᵐ w) (rc : r ∈ᵐ c)
    (p : Cell w c S D code z T n r i s) (q : Cell w c S D code z T n r d u) :
    i = d ∧ s = u := by
  obtain ⟨ps,j,nj,es⟩ := p
  obtain ⟨pu,k,nk,eu⟩ := q
  obtain rfl := ((a.toArena.tape rc).node a.zf a.hw a.hd a.zero nw).unique nj nk
  obtain rfl := es.single eu a.tree.1 a.inj
  have gs := ps.2.2.1.1
  have gu := pu.2.2.1.1
  exact ⟨a.zf.extSub (gs.sameDomain gu) (gu.sameDomain gs),rfl⟩

theorem link (nw : n ∈ᵐ w) (sm : Succ n m) (rc : r ∈ᵐ c)
    (p : Cell w c S D code z T n r i s) (q : Cell w c S D code z T m r d u) :
    Link w c S D code z T n r i s u ∧ i ∈ᵐ d := by
  have mw := a.zf.smem a.hw nw sm
  obtain ⟨d',u',c',prev⟩ := a.cells mw rc
  obtain ⟨rfl,rfl⟩ := a.unique mw rc q c'
  obtain ⟨i',s',l⟩ := prev n nw sm
  obtain ⟨rfl,rfl⟩ := a.unique nw rc p l.1
  exact ⟨l,q.1.2.2.1.1.domain l.2.2.choose_spec.1⟩

end Forest
end IU844
