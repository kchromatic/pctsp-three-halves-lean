module

meta import Uniform.Frontier.HomRecoveryLinear
meta import Uniform.Frontier.LinearField
import Uniform.Frontier.HomRecoveryLinear

-- Regression checks retained from the earlier PCTSP copy of the linear solver.
open WTAP.Frontier.Hom
#guard linear (2, [[1,-2]]) = [2/3,1/3]
#guard linear (2, [[1,-2],[2,-4]]) = [2/3,1/3]
#guard linear (2, [[2,1]]) = [-1,2]
#guard linear (1, []) = [1]
#guard linear (1, [[1]]) = []
