-- SPDX-License-Identifier: Apache-2.0
import ProcessorCoverage
open ProcessorCoverage

example : scan Resize_code.length Resize_code = (172,48,.complete) :=
  checked_Resize_code
